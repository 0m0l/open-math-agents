import OMAReductions.R_oeis_a219157_R1_H2_R1_H2_R1

-- The difference and weighted-sum branches are checked in the original predicate.
open OMA.S_oeis_a219157
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, Counted i p q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40151 (i : ℕ) (lo : 40151 ≤ i) (hi : i ≤ 40160) : Row i := by
  interval_cases i
  · exact ⟨40129, 11, by norm_num [Counted]⟩
  · exact ⟨39841, 311, by norm_num [Counted]⟩
  · exact ⟨39511, 107, by norm_num [Counted]⟩
  · exact ⟨41203, 1049, by norm_num [Counted]⟩
  · exact ⟨40039, 29, by norm_num [Counted]⟩
  · exact ⟨38449, 569, by norm_num [Counted]⟩
  · exact ⟨40039, 59, by norm_num [Counted]⟩
  · exact ⟨40153, 5, by norm_num [Counted]⟩
  · exact ⟨40129, 5, by norm_num [Counted]⟩
  · exact ⟨40429, 269, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40161 (i : ℕ) (lo : 40161 ≤ i) (hi : i ≤ 40170) : Row i := by
  interval_cases i
  · exact ⟨39373, 197, by norm_num [Counted]⟩
  · exact ⟨40153, 3, by norm_num [Counted]⟩
  · exact ⟨40153, 5, by norm_num [Counted]⟩
  · exact ⟨40153, 11, by norm_num [Counted]⟩
  · exact ⟨39343, 137, by norm_num [Counted]⟩
  · exact ⟨44383, 4217, by norm_num [Counted]⟩
  · exact ⟨39043, 281, by norm_num [Counted]⟩
  · exact ⟨40153, 5, by norm_num [Counted]⟩
  · exact ⟨37591, 1289, by norm_num [Counted]⟩
  · exact ⟨40153, 17, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40171 (i : ℕ) (lo : 40171 ≤ i) (hi : i ≤ 40180) : Row i := by
  interval_cases i
  · exact ⟨40153, 3, by norm_num [Counted]⟩
  · exact ⟨41203, 1031, by norm_num [Counted]⟩
  · exact ⟨40153, 5, by norm_num [Counted]⟩
  · exact ⟨39241, 311, by norm_num [Counted]⟩
  · exact ⟨40153, 11, by norm_num [Counted]⟩
  · exact ⟨40039, 137, by norm_num [Counted]⟩
  · exact ⟨37591, 431, by norm_num [Counted]⟩
  · exact ⟨40639, 461, by norm_num [Counted]⟩
  · exact ⟨37783, 599, by norm_num [Counted]⟩
  · exact ⟨40129, 17, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40181 (i : ℕ) (lo : 40181 ≤ i) (hi : i ≤ 40190) : Row i := by
  interval_cases i
  · exact ⟨40039, 71, by norm_num [Counted]⟩
  · exact ⟨40153, 29, by norm_num [Counted]⟩
  · exact ⟨40153, 5, by norm_num [Counted]⟩
  · exact ⟨40531, 347, by norm_num [Counted]⟩
  · exact ⟨39229, 239, by norm_num [Counted]⟩
  · exact ⟨40153, 11, by norm_num [Counted]⟩
  · exact ⟨40153, 17, by norm_num [Counted]⟩
  · exact ⟨40129, 59, by norm_num [Counted]⟩
  · exact ⟨39043, 191, by norm_num [Counted]⟩
  · exact ⟨40429, 239, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40191 (i : ℕ) (lo : 40191 ≤ i) (hi : i ≤ 40200) : Row i := by
  interval_cases i
  · exact ⟨35083, 1277, by norm_num [Counted]⟩
  · exact ⟨39511, 227, by norm_num [Counted]⟩
  · exact ⟨37591, 1301, by norm_num [Counted]⟩
  · exact ⟨40153, 41, by norm_num [Counted]⟩
  · exact ⟨40129, 11, by norm_num [Counted]⟩
  · exact ⟨41983, 1787, by norm_num [Counted]⟩
  · exact ⟨40153, 11, by norm_num [Counted]⟩
  · exact ⟨33811, 2129, by norm_num [Counted]⟩
  · exact ⟨39841, 179, by norm_num [Counted]⟩
  · exact ⟨40129, 71, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40201 (i : ℕ) (lo : 40201 ≤ i) (hi : i ≤ 40210) : Row i := by
  interval_cases i
  · exact ⟨30559, 1607, by norm_num [Counted]⟩
  · exact ⟨40429, 227, by norm_num [Counted]⟩
  · exact ⟨40039, 41, by norm_num [Counted]⟩
  · exact ⟨40153, 17, by norm_num [Counted]⟩
  · exact ⟨39511, 347, by norm_num [Counted]⟩
  · exact ⟨38329, 1877, by norm_num [Counted]⟩
  · exact ⟨37693, 419, by norm_num [Counted]⟩
  · exact ⟨40639, 431, by norm_num [Counted]⟩
  · exact ⟨37813, 599, by norm_num [Counted]⟩
  · exact ⟨37783, 809, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40211 (i : ℕ) (lo : 40211 ≤ i) (hi : i ≤ 40220) : Row i := by
  interval_cases i
  · exact ⟨40153, 29, by norm_num [Counted]⟩
  · exact ⟨40153, 59, by norm_num [Counted]⟩
  · exact ⟨40039, 29, by norm_num [Counted]⟩
  · exact ⟨41233, 1019, by norm_num [Counted]⟩
  · exact ⟨36931, 821, by norm_num [Counted]⟩
  · exact ⟨40129, 29, by norm_num [Counted]⟩
  · exact ⟨37363, 1427, by norm_num [Counted]⟩
  · exact ⟨40039, 179, by norm_num [Counted]⟩
  · exact ⟨40153, 11, by norm_num [Counted]⟩
  · exact ⟨40531, 311, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40221 (i : ℕ) (lo : 40221 ≤ i) (hi : i ≤ 40230) : Row i := by
  interval_cases i
  · exact ⟨40153, 17, by norm_num [Counted]⟩
  · exact ⟨34591, 1877, by norm_num [Counted]⟩
  · exact ⟨39841, 191, by norm_num [Counted]⟩
  · exact ⟨40153, 71, by norm_num [Counted]⟩
  · exact ⟨39043, 197, by norm_num [Counted]⟩
  · exact ⟨42223, 1997, by norm_num [Counted]⟩
  · exact ⟨39511, 179, by norm_num [Counted]⟩
  · exact ⟨39511, 239, by norm_num [Counted]⟩
  · exact ⟨38611, 809, by norm_num [Counted]⟩
  · exact ⟨40129, 101, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40231 (i : ℕ) (lo : 40231 ≤ i) (hi : i ≤ 40240) : Row i := by
  interval_cases i
  · exact ⟨40129, 17, by norm_num [Counted]⟩
  · exact ⟨40429, 197, by norm_num [Counted]⟩
  · exact ⟨39829, 101, by norm_num [Counted]⟩
  · exact ⟨38671, 521, by norm_num [Counted]⟩
  · exact ⟨40153, 41, by norm_num [Counted]⟩
  · exact ⟨40129, 107, by norm_num [Counted]⟩
  · exact ⟨39343, 149, by norm_num [Counted]⟩
  · exact ⟨40429, 191, by norm_num [Counted]⟩
  · exact ⟨39163, 269, by norm_num [Counted]⟩
  · exact ⟨40153, 29, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40241 (i : ℕ) (lo : 40241 ≤ i) (hi : i ≤ 40250) : Row i := by
  interval_cases i
  · exact ⟨40039, 101, by norm_num [Counted]⟩
  · exact ⟨38923, 1319, by norm_num [Counted]⟩
  · exact ⟨35281, 827, by norm_num [Counted]⟩
  · exact ⟨41521, 1277, by norm_num [Counted]⟩
  · exact ⟨40129, 29, by norm_num [Counted]⟩
  · exact ⟨38449, 599, by norm_num [Counted]⟩
  · exact ⟨40129, 59, by norm_num [Counted]⟩
  · exact ⟨39829, 419, by norm_num [Counted]⟩
  · exact ⟨34963, 881, by norm_num [Counted]⟩
  · exact ⟨40429, 179, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40251 (i : ℕ) (lo : 40251 ≤ i) (hi : i ≤ 40260) : Row i := by
  interval_cases i
  · exact ⟨39343, 227, by norm_num [Counted]⟩
  · exact ⟨40129, 41, by norm_num [Counted]⟩
  · exact ⟨40039, 107, by norm_num [Counted]⟩
  · exact ⟨40153, 101, by norm_num [Counted]⟩
  · exact ⟨40153, 17, by norm_num [Counted]⟩
  · exact ⟨42283, 2027, by norm_num [Counted]⟩
  · exact ⟨39829, 107, by norm_num [Counted]⟩
  · exact ⟨38461, 599, by norm_num [Counted]⟩
  · exact ⟨37021, 1619, by norm_num [Counted]⟩
  · exact ⟨40153, 107, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40261 (i : ℕ) (lo : 40261 ≤ i) (hi : i ≤ 40270) : Row i := by
  interval_cases i
  · exact ⟨28279, 1997, by norm_num [Counted]⟩
  · exact ⟨40531, 269, by norm_num [Counted]⟩
  · exact ⟨35899, 1091, by norm_num [Counted]⟩
  · exact ⟨37783, 827, by norm_num [Counted]⟩
  · exact ⟨39343, 461, by norm_num [Counted]⟩
  · exact ⟨40129, 137, by norm_num [Counted]⟩
  · exact ⟨39841, 71, by norm_num [Counted]⟩
  · exact ⟨40699, 431, by norm_num [Counted]⟩
  · exact ⟨40153, 29, by norm_num [Counted]⟩
  · exact ⟨39229, 347, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40271 (i : ℕ) (lo : 40271 ≤ i) (hi : i ≤ 40280) : Row i := by
  interval_cases i
  · exact ⟨40153, 59, by norm_num [Counted]⟩
  · exact ⟨39841, 431, by norm_num [Counted]⟩
  · exact ⟨34159, 1019, by norm_num [Counted]⟩
  · exact ⟨41761, 1487, by norm_num [Counted]⟩
  · exact ⟨40039, 59, by norm_num [Counted]⟩
  · exact ⟨40153, 41, by norm_num [Counted]⟩
  · exact ⟨39043, 617, by norm_num [Counted]⟩
  · exact ⟨40129, 149, by norm_num [Counted]⟩
  · exact ⟨37693, 431, by norm_num [Counted]⟩
  · exact ⟨40429, 149, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40281 (i : ℕ) (lo : 40281 ≤ i) (hi : i ≤ 40290) : Row i := by
  interval_cases i
  · exact ⟨39373, 227, by norm_num [Counted]⟩
  · exact ⟨39241, 347, by norm_num [Counted]⟩
  · exact ⟨39829, 227, by norm_num [Counted]⟩
  · exact ⟨37693, 2591, by norm_num [Counted]⟩
  · exact ⟨40039, 41, by norm_num [Counted]⟩
  · exact ⟨41143, 857, by norm_num [Counted]⟩
  · exact ⟨39163, 281, by norm_num [Counted]⟩
  · exact ⟨39841, 149, by norm_num [Counted]⟩
  · exact ⟨38671, 809, by norm_num [Counted]⟩
  · exact ⟨40153, 137, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40291 (i : ℕ) (lo : 40291 ≤ i) (hi : i ≤ 40300) : Row i := by
  interval_cases i
  · exact ⟨31729, 1427, by norm_num [Counted]⟩
  · exact ⟨40429, 137, by norm_num [Counted]⟩
  · exact ⟨40129, 41, by norm_num [Counted]⟩
  · exact ⟨37813, 827, by norm_num [Counted]⟩
  · exact ⟨40153, 71, by norm_num [Counted]⟩
  · exact ⟨36529, 3767, by norm_num [Counted]⟩
  · exact ⟨38611, 281, by norm_num [Counted]⟩
  · exact ⟨41179, 881, by norm_num [Counted]⟩
  · exact ⟨39511, 197, by norm_num [Counted]⟩
  · exact ⟨39043, 419, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40301 (i : ℕ) (lo : 40301 ≤ i) (hi : i ≤ 40310) : Row i := by
  interval_cases i
  · exact ⟨39163, 569, by norm_num [Counted]⟩
  · exact ⟨40153, 149, by norm_num [Counted]⟩
  · exact ⟨40129, 29, by norm_num [Counted]⟩
  · exact ⟨40531, 227, by norm_num [Counted]⟩
  · exact ⟨39229, 269, by norm_num [Counted]⟩
  · exact ⟨40129, 59, by norm_num [Counted]⟩
  · exact ⟨39829, 239, by norm_num [Counted]⟩
  · exact ⟨40129, 179, by norm_num [Counted]⟩
  · exact ⟨39163, 191, by norm_num [Counted]⟩
  · exact ⟨41611, 1301, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40311 (i : ℕ) (lo : 40311 ≤ i) (hi : i ≤ 40320) : Row i := by
  interval_cases i
  · exact ⟨38923, 347, by norm_num [Counted]⟩
  · exact ⟨38749, 521, by norm_num [Counted]⟩
  · exact ⟨40039, 137, by norm_num [Counted]⟩
  · exact ⟨39163, 1151, by norm_num [Counted]⟩
  · exact ⟨39241, 179, by norm_num [Counted]⟩
  · exact ⟨41143, 827, by norm_num [Counted]⟩
  · exact ⟨40153, 41, by norm_num [Counted]⟩
  · exact ⟨39511, 269, by norm_num [Counted]⟩
  · exact ⟨39841, 239, by norm_num [Counted]⟩
  · exact ⟨40129, 191, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40321 (i : ℕ) (lo : 40321 ≤ i) (hi : i ≤ 40330) : Row i := by
  interval_cases i
  · exact ⟨38239, 347, by norm_num [Counted]⟩
  · exact ⟨40429, 107, by norm_num [Counted]⟩
  · exact ⟨40039, 71, by norm_num [Counted]⟩
  · exact ⟨34963, 1787, by norm_num [Counted]⟩
  · exact ⟨39043, 641, by norm_num [Counted]⟩
  · exact ⟨40129, 197, by norm_num [Counted]⟩
  · exact ⟨40153, 29, by norm_num [Counted]⟩
  · exact ⟨40429, 101, by norm_num [Counted]⟩
  · exact ⟨39373, 239, by norm_num [Counted]⟩
  · exact ⟨40153, 59, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40331 (i : ℕ) (lo : 40331 ≤ i) (hi : i ≤ 40340) : Row i := by
  interval_cases i
  · exact ⟨40129, 101, by norm_num [Counted]⟩
  · exact ⟨40153, 179, by norm_num [Counted]⟩
  · exact ⟨39511, 137, by norm_num [Counted]⟩
  · exact ⟨40531, 197, by norm_num [Counted]⟩
  · exact ⟨38611, 431, by norm_num [Counted]⟩
  · exact ⟨39043, 431, by norm_num [Counted]⟩
  · exact ⟨40039, 149, by norm_num [Counted]⟩
  · exact ⟨39511, 827, by norm_num [Counted]⟩
  · exact ⟨38653, 281, by norm_num [Counted]⟩
  · exact ⟨40531, 191, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40341 (i : ℕ) (lo : 40341 ≤ i) (hi : i ≤ 40350) : Row i := by
  interval_cases i
  · exact ⟨32833, 1877, by norm_num [Counted]⟩
  · exact ⟨40129, 71, by norm_num [Counted]⟩
  · exact ⟨40129, 107, by norm_num [Counted]⟩
  · exact ⟨40153, 191, by norm_num [Counted]⟩
  · exact ⟨39163, 197, by norm_num [Counted]⟩
  · exact ⟨41203, 857, by norm_num [Counted]⟩
  · exact ⟨38671, 419, by norm_num [Counted]⟩
  · exact ⟨37201, 1049, by norm_num [Counted]⟩
  · exact ⟨39511, 419, by norm_num [Counted]⟩
  · exact ⟨40153, 197, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40351 (i : ℕ) (lo : 40351 ≤ i) (hi : i ≤ 40360) : Row i := by
  interval_cases i
  · exact ⟨20809, 3257, by norm_num [Counted]⟩
  · exact ⟨40531, 179, by norm_num [Counted]⟩
  · exact ⟨39229, 281, by norm_num [Counted]⟩
  · exact ⟨39511, 281, by norm_num [Counted]⟩
  · exact ⟨40153, 101, by norm_num [Counted]⟩
  · exact ⟨40129, 227, by norm_num [Counted]⟩
  · exact ⟨38923, 239, by norm_num [Counted]⟩
  · exact ⟨40429, 71, by norm_num [Counted]⟩
  · exact ⟨36931, 857, by norm_num [Counted]⟩
  · exact ⟨40039, 107, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40361 (i : ℕ) (lo : 40361 ≤ i) (hi : i ≤ 40370) : Row i := by
  interval_cases i
  · exact ⟨39163, 599, by norm_num [Counted]⟩
  · exact ⟨39841, 521, by norm_num [Counted]⟩
  · exact ⟨38749, 269, by norm_num [Counted]⟩
  · exact ⟨41413, 1049, by norm_num [Counted]⟩
  · exact ⟨40129, 59, by norm_num [Counted]⟩
  · exact ⟨40153, 71, by norm_num [Counted]⟩
  · exact ⟨40153, 107, by norm_num [Counted]⟩
  · exact ⟨40129, 239, by norm_num [Counted]⟩
  · exact ⟨37783, 431, by norm_num [Counted]⟩
  · exact ⟨40429, 59, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40371 (i : ℕ) (lo : 40371 ≤ i) (hi : i ≤ 40380) : Row i := by
  interval_cases i
  · exact ⟨26263, 3527, by norm_num [Counted]⟩
  · exact ⟨38449, 641, by norm_num [Counted]⟩
  · exact ⟨39511, 431, by norm_num [Counted]⟩
  · exact ⟨39343, 1031, by norm_num [Counted]⟩
  · exact ⟨40129, 41, by norm_num [Counted]⟩
  · exact ⟨41203, 827, by norm_num [Counted]⟩
  · exact ⟨39829, 137, by norm_num [Counted]⟩
  · exact ⟨39841, 179, by norm_num [Counted]⟩
  · exact ⟨39841, 269, by norm_num [Counted]⟩
  · exact ⟨40153, 227, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40381 (i : ℕ) (lo : 40381 ≤ i) (hi : i ≤ 40390) : Row i := by
  interval_cases i
  · exact ⟨32719, 1277, by norm_num [Counted]⟩
  · exact ⟨40531, 149, by norm_num [Counted]⟩
  · exact ⟨32059, 2081, by norm_num [Counted]⟩
  · exact ⟨39343, 347, by norm_num [Counted]⟩
  · exact ⟨39343, 521, by norm_num [Counted]⟩
  · exact ⟨40039, 347, by norm_num [Counted]⟩
  · exact ⟨39241, 191, by norm_num [Counted]⟩
  · exact ⟨40429, 41, by norm_num [Counted]⟩
  · exact ⟨40153, 59, by norm_num [Counted]⟩
  · exact ⟨36109, 1427, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40391 (i : ℕ) (lo : 40391 ≤ i) (hi : i ≤ 40400) : Row i := by
  interval_cases i
  · exact ⟨39829, 281, by norm_num [Counted]⟩
  · exact ⟨40153, 239, by norm_num [Counted]⟩
  · exact ⟨40039, 59, by norm_num [Counted]⟩
  · exact ⟨40531, 137, by norm_num [Counted]⟩
  · exact ⟨38671, 431, by norm_num [Counted]⟩
  · exact ⟨37339, 1019, by norm_num [Counted]⟩
  · exact ⟨40039, 179, by norm_num [Counted]⟩
  · exact ⟨40129, 269, by norm_num [Counted]⟩
  · exact ⟨40153, 41, by norm_num [Counted]⟩
  · exact ⟨40429, 29, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40401 (i : ℕ) (lo : 40401 ≤ i) (hi : i ≤ 40410) : Row i := by
  interval_cases i
  · exact ⟨32413, 1997, by norm_num [Counted]⟩
  · exact ⟨39829, 191, by norm_num [Counted]⟩
  · exact ⟨40129, 137, by norm_num [Counted]⟩
  · exact ⟨39373, 1031, by norm_num [Counted]⟩
  · exact ⟨39511, 149, by norm_num [Counted]⟩
  · exact ⟨41233, 827, by norm_num [Counted]⟩
  · exact ⟨39163, 311, by norm_num [Counted]⟩
  · exact ⟨38611, 599, by norm_num [Counted]⟩
  · exact ⟨35731, 2339, by norm_num [Counted]⟩
  · exact ⟨40129, 281, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40411 (i : ℕ) (lo : 40411 ≤ i) (hi : i ≤ 40420) : Row i := by
  interval_cases i
  · exact ⟨39229, 197, by norm_num [Counted]⟩
  · exact ⟨40429, 17, by norm_num [Counted]⟩
  · exact ⟨40129, 71, by norm_num [Counted]⟩
  · exact ⟨39841, 191, by norm_num [Counted]⟩
  · exact ⟨39373, 521, by norm_num [Counted]⟩
  · exact ⟨38749, 1667, by norm_num [Counted]⟩
  · exact ⟨39343, 179, by norm_num [Counted]⟩
  · exact ⟨40429, 11, by norm_num [Counted]⟩
  · exact ⟨39511, 227, by norm_num [Counted]⟩
  · exact ⟨39829, 197, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40421 (i : ℕ) (lo : 40421 ≤ i) (hi : i ≤ 40430) : Row i := by
  interval_cases i
  · exact ⟨40039, 191, by norm_num [Counted]⟩
  · exact ⟨40153, 269, by norm_num [Counted]⟩
  · exact ⟨39241, 197, by norm_num [Counted]⟩
  · exact ⟨40429, 5, by norm_num [Counted]⟩
  · exact ⟨39829, 149, by norm_num [Counted]⟩
  · exact ⟨39043, 461, by norm_num [Counted]⟩
  · exact ⟨40153, 137, by norm_num [Counted]⟩
  · exact ⟨39829, 599, by norm_num [Counted]⟩
  · exact ⟨31723, 1451, by norm_num [Counted]⟩
  · exact ⟨40531, 101, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40431 (i : ℕ) (lo : 40431 ≤ i) (hi : i ≤ 40440) : Row i := by
  interval_cases i
  · exact ⟨39043, 347, by norm_num [Counted]⟩
  · exact ⟨40129, 101, by norm_num [Counted]⟩
  · exact ⟨40039, 197, by norm_num [Counted]⟩
  · exact ⟨40429, 5, by norm_num [Counted]⟩
  · exact ⟨39829, 101, by norm_num [Counted]⟩
  · exact ⟨42223, 1787, by norm_num [Counted]⟩
  · exact ⟨40153, 71, by norm_num [Counted]⟩
  · exact ⟨40429, 3, by norm_num [Counted]⟩
  · exact ⟨40429, 5, by norm_num [Counted]⟩
  · exact ⟨40429, 11, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40441 (i : ℕ) (lo : 40441 ≤ i) (hi : i ≤ 40450) : Row i := by
  interval_cases i
  · exact ⟨28279, 2027, by norm_num [Counted]⟩
  · exact ⟨40639, 197, by norm_num [Counted]⟩
  · exact ⟨40039, 101, by norm_num [Counted]⟩
  · exact ⟨40429, 5, by norm_num [Counted]⟩
  · exact ⟨39163, 641, by norm_num [Counted]⟩
  · exact ⟨40429, 17, by norm_num [Counted]⟩
  · exact ⟨40429, 3, by norm_num [Counted]⟩
  · exact ⟨40639, 191, by norm_num [Counted]⟩
  · exact ⟨40429, 5, by norm_num [Counted]⟩
  · exact ⟨40129, 107, by norm_num [Counted]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 40151 ≤ i) (hi : i ≤ 40450) : Row i := by
  by_cases hb40151 : i ≤ 40160
  · exact cases40151 i (by omega) hb40151
  by_cases hb40161 : i ≤ 40170
  · exact cases40161 i (by omega) hb40161
  by_cases hb40171 : i ≤ 40180
  · exact cases40171 i (by omega) hb40171
  by_cases hb40181 : i ≤ 40190
  · exact cases40181 i (by omega) hb40181
  by_cases hb40191 : i ≤ 40200
  · exact cases40191 i (by omega) hb40191
  by_cases hb40201 : i ≤ 40210
  · exact cases40201 i (by omega) hb40201
  by_cases hb40211 : i ≤ 40220
  · exact cases40211 i (by omega) hb40211
  by_cases hb40221 : i ≤ 40230
  · exact cases40221 i (by omega) hb40221
  by_cases hb40231 : i ≤ 40240
  · exact cases40231 i (by omega) hb40231
  by_cases hb40241 : i ≤ 40250
  · exact cases40241 i (by omega) hb40241
  by_cases hb40251 : i ≤ 40260
  · exact cases40251 i (by omega) hb40251
  by_cases hb40261 : i ≤ 40270
  · exact cases40261 i (by omega) hb40261
  by_cases hb40271 : i ≤ 40280
  · exact cases40271 i (by omega) hb40271
  by_cases hb40281 : i ≤ 40290
  · exact cases40281 i (by omega) hb40281
  by_cases hb40291 : i ≤ 40300
  · exact cases40291 i (by omega) hb40291
  by_cases hb40301 : i ≤ 40310
  · exact cases40301 i (by omega) hb40301
  by_cases hb40311 : i ≤ 40320
  · exact cases40311 i (by omega) hb40311
  by_cases hb40321 : i ≤ 40330
  · exact cases40321 i (by omega) hb40321
  by_cases hb40331 : i ≤ 40340
  · exact cases40331 i (by omega) hb40331
  by_cases hb40341 : i ≤ 40350
  · exact cases40341 i (by omega) hb40341
  by_cases hb40351 : i ≤ 40360
  · exact cases40351 i (by omega) hb40351
  by_cases hb40361 : i ≤ 40370
  · exact cases40361 i (by omega) hb40361
  by_cases hb40371 : i ≤ 40380
  · exact cases40371 i (by omega) hb40371
  by_cases hb40381 : i ≤ 40390
  · exact cases40381 i (by omega) hb40381
  by_cases hb40391 : i ≤ 40400
  · exact cases40391 i (by omega) hb40391
  by_cases hb40401 : i ≤ 40410
  · exact cases40401 i (by omega) hb40401
  by_cases hb40411 : i ≤ 40420
  · exact cases40411 i (by omega) hb40411
  by_cases hb40421 : i ≤ 40430
  · exact cases40421 i (by omega) hb40421
  by_cases hb40431 : i ≤ 40440
  · exact cases40431 i (by omega) hb40431
  exact cases40441 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a219157_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
