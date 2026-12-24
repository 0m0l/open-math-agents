import OMAReductions.R_oeis_a258811_R1_H1_R1_H2_R1

-- Choose two twin-prime pairs whose midpoints differ by a factor i.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ (p+2).Prime ∧ q.Prime ∧ (q+2).Prime ∧ q+1=i*(p+1) ∧ p+i ≤ i^2+5

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 160) : Row i := by
  interval_cases i
  · exact ⟨419, 63419, by norm_num⟩
  · exact ⟨419, 63839, by norm_num⟩
  · exact ⟨179, 27539, by norm_num⟩
  · exact ⟨59, 9239, by norm_num⟩
  · exact ⟨17, 2789, by norm_num⟩
  · exact ⟨11, 1871, by norm_num⟩
  · exact ⟨59, 9419, by norm_num⟩
  · exact ⟨419, 66359, by norm_num⟩
  · exact ⟨179, 28619, by norm_num⟩
  · exact ⟨29, 4799, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases161 (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 170) : Row i := by
  interval_cases i
  · exact ⟨11, 1931, by norm_num⟩
  · exact ⟨59, 9719, by norm_num⟩
  · exact ⟨2309, 376529, by norm_num⟩
  · exact ⟨269, 44279, by norm_num⟩
  · exact ⟨3, 659, by norm_num⟩
  · exact ⟨179, 29879, by norm_num⟩
  · exact ⟨29, 5009, by norm_num⟩
  · exact ⟨599, 100799, by norm_num⟩
  · exact ⟨11, 2027, by norm_num⟩
  · exact ⟨5, 1019, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases171 (i : ℕ) (lo : 171 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨191, 32831, by norm_num⟩
  · exact ⟨5, 1031, by norm_num⟩
  · exact ⟨239, 41519, by norm_num⟩
  · exact ⟨11, 2087, by norm_num⟩
  · exact ⟨5, 1049, by norm_num⟩
  · exact ⟨11, 2111, by norm_num⟩
  · exact ⟨5, 1061, by norm_num⟩
  · exact ⟨149, 26699, by norm_num⟩
  · exact ⟨191, 34367, by norm_num⟩
  · exact ⟨41, 7559, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 190) : Row i := by
  interval_cases i
  · exact ⟨17, 3257, by norm_num⟩
  · exact ⟨5, 1091, by norm_num⟩
  · exact ⟨179, 32939, by norm_num⟩
  · exact ⟨29, 5519, by norm_num⟩
  · exact ⟨17, 3329, by norm_num⟩
  · exact ⟨59, 11159, by norm_num⟩
  · exact ⟨419, 78539, by norm_num⟩
  · exact ⟨29, 5639, by norm_num⟩
  · exact ⟨11, 2267, by norm_num⟩
  · exact ⟨71, 13679, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases191 (i : ℕ) (lo : 191 ≤ i) (hi : i ≤ 200) : Row i := by
  interval_cases i
  · exact ⟨599, 114599, by norm_num⟩
  · exact ⟨5, 1151, by norm_num⟩
  · exact ⟨5099, 984299, by norm_num⟩
  · exact ⟨2087, 405071, by norm_num⟩
  · exact ⟨11, 2339, by norm_num⟩
  · exact ⟨17, 3527, by norm_num⟩
  · exact ⟨569, 112289, by norm_num⟩
  · exact ⟨599, 118799, by norm_num⟩
  · exact ⟨17, 3581, by norm_num⟩
  · exact ⟨107, 21599, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨137, 27737, by norm_num⟩
  · exact ⟨239, 48479, by norm_num⟩
  · exact ⟨29, 6089, by norm_num⟩
  · exact ⟨17, 3671, by norm_num⟩
  · exact ⟨5, 1229, by norm_num⟩
  · exact ⟨101, 21011, by norm_num⟩
  · exact ⟨3, 827, by norm_num⟩
  · exact ⟨239, 49919, by norm_num⟩
  · exact ⟨29, 6269, by norm_num⟩
  · exact ⟨29, 6299, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 220) : Row i := by
  interval_cases i
  · exact ⟨41, 8861, by norm_num⟩
  · exact ⟨29, 6359, by norm_num⟩
  · exact ⟨5, 1277, by norm_num⟩
  · exact ⟨17, 3851, by norm_num⟩
  · exact ⟨5, 1289, by norm_num⟩
  · exact ⟨11, 2591, by norm_num⟩
  · exact ⟨5, 1301, by norm_num⟩
  · exact ⟨179, 39239, by norm_num⟩
  · exact ⟨29, 6569, by norm_num⟩
  · exact ⟨5, 1319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases221 (i : ℕ) (lo : 221 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact ⟨41, 9281, by norm_num⟩
  · exact ⟨29, 6659, by norm_num⟩
  · exact ⟨29, 6689, by norm_num⟩
  · exact ⟨11, 2687, by norm_num⟩
  · exact ⟨17, 4049, by norm_num⟩
  · exact ⟨11, 2711, by norm_num⟩
  · exact ⟨4049, 919349, by norm_num⟩
  · exact ⟨59, 13679, by norm_num⟩
  · exact ⟨29, 6869, by norm_num⟩
  · exact ⟨149, 34499, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨17, 4157, by norm_num⟩
  · exact ⟨29, 6959, by norm_num⟩
  · exact ⟨419, 97859, by norm_num⟩
  · exact ⟨461, 108107, by norm_num⟩
  · exact ⟨17, 4229, by norm_num⟩
  · exact ⟨1091, 257711, by norm_num⟩
  · exact ⟨659, 156419, by norm_num⟩
  · exact ⟨5, 1427, by norm_num⟩
  · exact ⟨41, 10037, by norm_num⟩
  · exact ⟨419, 100799, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 250) : Row i := by
  interval_cases i
  · exact ⟨17, 4337, by norm_num⟩
  · exact ⟨5, 1451, by norm_num⟩
  · exact ⟨419, 102059, by norm_num⟩
  · exact ⟨197, 48311, by norm_num⟩
  · exact ⟨29, 7349, by norm_num⟩
  · exact ⟨41, 10331, by norm_num⟩
  · exact ⟨5, 1481, by norm_num⟩
  · exact ⟨5, 1487, by norm_num⟩
  · exact ⟨17, 4481, by norm_num⟩
  · exact ⟨11, 2999, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases251 (i : ℕ) (lo : 251 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨17, 4517, by norm_num⟩
  · exact ⟨29, 7559, by norm_num⟩
  · exact ⟨29, 7589, by norm_num⟩
  · exact ⟨71, 18287, by norm_num⟩
  · exact ⟨3, 1019, by norm_num⟩
  · exact ⟨59, 15359, by norm_num⟩
  · exact ⟨2729, 701609, by norm_num⟩
  · exact ⟨3, 1031, by norm_num⟩
  · exact ⟨227, 59051, by norm_num⟩
  · exact ⟨11, 3119, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨419, 109619, by norm_num⟩
  · exact ⟨28349, 7427699, by norm_num⟩
  · exact ⟨569, 149909, by norm_num⟩
  · exact ⟨11, 3167, by norm_num⟩
  · exact ⟨29, 7949, by norm_num⟩
  · exact ⟨17, 4787, by norm_num⟩
  · exact ⟨29, 8009, by norm_num⟩
  · exact ⟨5, 1607, by norm_num⟩
  · exact ⟨59, 16139, by norm_num⟩
  · exact ⟨5, 1619, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact ⟨11, 3251, by norm_num⟩
  · exact ⟨3329, 905759, by norm_num⟩
  · exact ⟨3, 1091, by norm_num⟩
  · exact ⟨17, 4931, by norm_num⟩
  · exact ⟨11, 3299, by norm_num⟩
  · exact ⟨17, 4967, by norm_num⟩
  · exact ⟨1319, 365639, by norm_num⟩
  · exact ⟨5, 1667, by norm_num⟩
  · exact ⟨17, 5021, by norm_num⟩
  · exact ⟨11, 3359, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact ⟨11, 3371, by norm_num⟩
  · exact ⟨809, 228419, by norm_num⟩
  · exact ⟨5, 1697, by norm_num⟩
  · exact ⟨311, 88607, by norm_num⟩
  · exact ⟨41, 11969, by norm_num⟩
  · exact ⟨149, 42899, by norm_num⟩
  · exact ⟨5, 1721, by norm_num⟩
  · exact ⟨3, 1151, by norm_num⟩
  · exact ⟨11, 3467, by norm_num⟩
  · exact ⟨107, 31319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨149, 43649, by norm_num⟩
  · exact ⟨13679, 3994559, by norm_num⟩
  · exact ⟨59, 17579, by norm_num⟩
  · exact ⟨11, 3527, by norm_num⟩
  · exact ⟨11, 3539, by norm_num⟩
  · exact ⟨137, 40847, by norm_num⟩
  · exact ⟨2999, 890999, by norm_num⟩
  · exact ⟨5, 1787, by norm_num⟩
  · exact ⟨29, 8969, by norm_num⟩
  · exact ⟨29, 8999, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 310) : Row i := by
  interval_cases i
  · exact ⟨17, 5417, by norm_num⟩
  · exact ⟨59, 18119, by norm_num⟩
  · exact ⟨179, 54539, by norm_num⟩
  · exact ⟨107, 32831, by norm_num⟩
  · exact ⟨107, 32939, by norm_num⟩
  · exact ⟨11, 3671, by norm_num⟩
  · exact ⟨149, 46049, by norm_num⟩
  · exact ⟨29, 9239, by norm_num⟩
  · exact ⟨59, 18539, by norm_num⟩
  · exact ⟨197, 61379, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases311 (i : ℕ) (lo : 311 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨101, 31721, by norm_num⟩
  · exact ⟨5, 1871, by norm_num⟩
  · exact ⟨5, 1877, by norm_num⟩
  · exact ⟨11, 3767, by norm_num⟩
  · exact ⟨347, 109619, by norm_num⟩
  · exact ⟨107, 34127, by norm_num⟩
  · exact ⟨239, 76079, by norm_num⟩
  · exact ⟨59, 19079, by norm_num⟩
  · exact ⟨17, 5741, by norm_num⟩
  · exact ⟨71, 23039, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨11, 3851, by norm_num⟩
  · exact ⟨5, 1931, by norm_num⟩
  · exact ⟨59, 19379, by norm_num⟩
  · exact ⟨29, 9719, by norm_num⟩
  · exact ⟨5, 1949, by norm_num⟩
  · exact ⟨17, 5867, by norm_num⟩
  · exact ⟨419, 137339, by norm_num⟩
  · exact ⟨149, 49199, by norm_num⟩
  · exact ⟨71, 23687, by norm_num⟩
  · exact ⟨3, 1319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 340) : Row i := by
  interval_cases i
  · exact ⟨29, 9929, by norm_num⟩
  · exact ⟨1949, 647399, by norm_num⟩
  · exact ⟨5, 1997, by norm_num⟩
  · exact ⟨137, 46091, by norm_num⟩
  · exact ⟨11, 4019, by norm_num⟩
  · exact ⟨347, 116927, by norm_num⟩
  · exact ⟨149, 50549, by norm_num⟩
  · exact ⟨5, 2027, by norm_num⟩
  · exact ⟨311, 105767, by norm_num⟩
  · exact ⟨821, 279479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases341 (i : ℕ) (lo : 341 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact ⟨11, 4091, by norm_num⟩
  · exact ⟨179, 61559, by norm_num⟩
  · exact ⟨659, 226379, by norm_num⟩
  · exact ⟨11, 4127, by norm_num⟩
  · exact ⟨2087, 720359, by norm_num⟩
  · exact ⟨227, 78887, by norm_num⟩
  · exact ⟨5, 2081, by norm_num⟩
  · exact ⟨5, 2087, by norm_num⟩
  · exact ⟨107, 37691, by norm_num⟩
  · exact ⟨17, 6299, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨29, 10529, by norm_num⟩
  · exact ⟨5, 2111, by norm_num⟩
  · exact ⟨569, 201209, by norm_num⟩
  · exact ⟨41, 14867, by norm_num⟩
  · exact ⟨5, 2129, by norm_num⟩
  · exact ⟨11, 4271, by norm_num⟩
  · exact ⟨3, 1427, by norm_num⟩
  · exact ⟨1049, 375899, by norm_num⟩
  · exact ⟨71, 25847, by norm_num⟩
  · exact ⟨59, 21599, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 370) : Row i := by
  interval_cases i
  · exact ⟨461, 166781, by norm_num⟩
  · exact ⟨29, 10859, by norm_num⟩
  · exact ⟨3, 1451, by norm_num⟩
  · exact ⟨17, 6551, by norm_num⟩
  · exact ⟨17, 6569, by norm_num⟩
  · exact ⟨197, 72467, by norm_num⟩
  · exact ⟨149, 55049, by norm_num⟩
  · exact ⟨3359, 1236479, by norm_num⟩
  · exact ⟨29, 11069, by norm_num⟩
  · exact ⟨17, 6659, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases371 (i : ℕ) (lo : 371 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact ⟨41, 15581, by norm_num⟩
  · exact ⟨3, 1487, by norm_num⟩
  · exact ⟨5, 2237, by norm_num⟩
  · exact ⟨149, 56099, by norm_num⟩
  · exact ⟨1949, 731249, by norm_num⟩
  · exact ⟨281, 106031, by norm_num⟩
  · exact ⟨59, 22619, by norm_num⟩
  · exact ⟨5, 2267, by norm_num⟩
  · exact ⟨11, 4547, by norm_num⟩
  · exact ⟨1301, 494759, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact ⟨59, 22859, by norm_num⟩
  · exact ⟨17789, 6795779, by norm_num⟩
  · exact ⟨29, 11489, by norm_num⟩
  · exact ⟨59, 23039, by norm_num⟩
  · exact ⟨5, 2309, by norm_num⟩
  · exact ⟨17, 6947, by norm_num⟩
  · exact ⟨2549, 986849, by norm_num⟩
  · exact ⟨269, 104759, by norm_num⟩
  · exact ⟨311, 121367, by norm_num⟩
  · exact ⟨5, 2339, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 400) : Row i := by
  interval_cases i
  · exact ⟨179, 70379, by norm_num⟩
  · exact ⟨569, 223439, by norm_num⟩
  · exact ⟨659, 259379, by norm_num⟩
  · exact ⟨179, 70919, by norm_num⟩
  · exact ⟨1319, 521399, by norm_num⟩
  · exact ⟨17, 7127, by norm_num⟩
  · exact ⟨5, 2381, by norm_num⟩
  · exact ⟨29, 11939, by norm_num⟩
  · exact ⟨11, 4787, by norm_num⟩
  · exact ⟨11, 4799, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases401 (i : ℕ) (lo : 401 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact ⟨137, 55337, by norm_num⟩
  · exact ⟨3, 1607, by norm_num⟩
  · exact ⟨59, 24179, by norm_num⟩
  · exact ⟨461, 186647, by norm_num⟩
  · exact ⟨3, 1619, by norm_num⟩
  · exact ⟨17, 7307, by norm_num⟩
  · exact ⟨59, 24419, by norm_num⟩
  · exact ⟨29, 12239, by norm_num⟩
  · exact ⟨227, 93251, by norm_num⟩
  · exact ⟨107, 44279, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact ⟨11, 4931, by norm_num⟩
  · exact ⟨179, 74159, by norm_num⟩
  · exact ⟨2129, 879689, by norm_num⟩
  · exact ⟨11, 4967, by norm_num⟩
  · exact ⟨71, 29879, by norm_num⟩
  · exact ⟨17, 7487, by norm_num⟩
  · exact ⟨3, 1667, by norm_num⟩
  · exact ⟨29, 12539, by norm_num⟩
  · exact ⟨41, 17597, by norm_num⟩
  · exact ⟨17, 7559, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 430) : Row i := by
  interval_cases i
  · exact ⟨41, 17681, by norm_num⟩
  · exact ⟨239, 101279, by norm_num⟩
  · exact ⟨6299, 2664899, by norm_num⟩
  · exact ⟨149, 63599, by norm_num⟩
  · exact ⟨5, 2549, by norm_num⟩
  · exact ⟨137, 58787, by norm_num⟩
  · exact ⟨3329, 1421909, by norm_num⟩
  · exact ⟨599, 256799, by norm_num⟩
  · exact ⟨419, 180179, by norm_num⟩
  · exact ⟨41, 18059, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases431 (i : ℕ) (lo : 431 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact ⟨17, 7757, by norm_num⟩
  · exact ⟨5, 2591, by norm_num⟩
  · exact ⟨569, 246809, by norm_num⟩
  · exact ⟨71, 31247, by norm_num⟩
  · exact ⟨71, 31319, by norm_num⟩
  · exact ⟨11, 5231, by norm_num⟩
  · exact ⟨269, 117989, by norm_num⟩
  · exact ⟨149, 65699, by norm_num⟩
  · exact ⟨239, 105359, by norm_num⟩
  · exact ⟨11, 5279, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact ⟨41, 18521, by norm_num⟩
  · exact ⟨179, 79559, by norm_num⟩
  · exact ⟨5, 2657, by norm_num⟩
  · exact ⟨419, 186479, by norm_num⟩
  · exact ⟨17, 8009, by norm_num⟩
  · exact ⟨1019, 454919, by norm_num⟩
  · exact ⟨3, 1787, by norm_num⟩
  · exact ⟨5, 2687, by norm_num⟩
  · exact ⟨821, 369077, by norm_num⟩
  · exact ⟨2129, 958499, by norm_num⟩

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

theorem OMA.solution : OMA.R_oeis_a258811_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
