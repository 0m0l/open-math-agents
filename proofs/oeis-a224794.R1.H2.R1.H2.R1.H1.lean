import OMAReductions.R_oeis_a224794_R1_H2_R1_H2_R1

-- For noncubes, add a prime cube to obtain twice a prime.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  (¬ ∃ c : ℕ, n=c^3) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*p=n+q^3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases154 (i : ℕ) (lo : 154 ≤ i) (hi : i ≤ 163) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3594683, 193, by norm_num⟩
  · exact fun _ => ⟨821, 11, by norm_num⟩
  · exact fun _ => ⟨113647, 61, by norm_num⟩
  · exact fun _ => ⟨823, 11, by norm_num⟩
  · exact fun _ => ⟨74597, 53, by norm_num⟩
  · exact fun _ => ⟨173, 3, by norm_num⟩
  · exact fun _ => ⟨223, 5, by norm_num⟩
  · exact fun _ => ⟨827, 11, by norm_num⟩
  · exact fun _ => ⟨194671, 73, by norm_num⟩
  · exact fun _ => ⟨829, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases164 (i : ℕ) (lo : 164 ≤ i) (hi : i ≤ 173) : Row i := by
  interval_cases i
  · exact fun _ => ⟨227, 5, by norm_num⟩
  · exact fun _ => ⟨179, 3, by norm_num⟩
  · exact fun _ => ⟨229, 5, by norm_num⟩
  · exact fun _ => ⟨181, 3, by norm_num⟩
  · exact fun _ => ⟨3594697, 193, by norm_num⟩
  · exact fun _ => ⟨52081, 47, by norm_num⟩
  · exact fun _ => ⟨233, 5, by norm_num⟩
  · exact fun h => absurd ⟨7, rfl⟩ h
  · exact fun _ => ⟨74611, 53, by norm_num⟩
  · exact fun _ => ⟨839, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases174 (i : ℕ) (lo : 174 ≤ i) (hi : i ≤ 183) : Row i := by
  interval_cases i
  · exact fun _ => ⟨194683, 73, by norm_num⟩
  · exact fun _ => ⟨347, 7, by norm_num⟩
  · exact fun _ => ⟨239, 5, by norm_num⟩
  · exact fun _ => ⟨191, 3, by norm_num⟩
  · exact fun _ => ⟨241, 5, by norm_num⟩
  · exact fun _ => ⟨193, 3, by norm_num⟩
  · exact fun _ => ⟨1279, 13, by norm_num⟩
  · exact fun _ => ⟨353, 7, by norm_num⟩
  · exact fun _ => ⟨12377, 29, by norm_num⟩
  · exact fun _ => ⟨197, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases184 (i : ℕ) (lo : 184 ≤ i) (hi : i ≤ 193) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1283, 13, by norm_num⟩
  · exact fun _ => ⟨199, 3, by norm_num⟩
  · exact fun _ => ⟨456523, 97, by norm_num⟩
  · exact fun _ => ⟨359, 7, by norm_num⟩
  · exact fun _ => ⟨251, 5, by norm_num⟩
  · exact fun _ => ⟨150571, 67, by norm_num⟩
  · exact fun _ => ⟨1289, 13, by norm_num⟩
  · exact fun _ => ⟨857, 11, by norm_num⟩
  · exact fun _ => ⟨1291, 13, by norm_num⟩
  · exact fun _ => ⟨859, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases194 (i : ℕ) (lo : 194 ≤ i) (hi : i ≤ 203) : Row i := by
  interval_cases i
  · exact fun _ => ⟨257, 5, by norm_num⟩
  · exact fun _ => ⟨367, 7, by norm_num⟩
  · exact fun _ => ⟨12391, 29, by norm_num⟩
  · exact fun _ => ⟨211, 3, by norm_num⟩
  · exact fun _ => ⟨1297, 13, by norm_num⟩
  · exact fun _ => ⟨39953, 43, by norm_num⟩
  · exact fun _ => ⟨263, 5, by norm_num⟩
  · exact fun _ => ⟨373, 7, by norm_num⟩
  · exact fun _ => ⟨1301, 13, by norm_num⟩
  · exact fun _ => ⟨6287, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases204 (i : ℕ) (lo : 204 ≤ i) (hi : i ≤ 213) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1303, 13, by norm_num⟩
  · exact fun _ => ⟨15101, 31, by norm_num⟩
  · exact fun _ => ⟨269, 5, by norm_num⟩
  · exact fun _ => ⟨379, 7, by norm_num⟩
  · exact fun _ => ⟨271, 5, by norm_num⟩
  · exact fun _ => ⟨223, 3, by norm_num⟩
  · exact fun _ => ⟨25537, 37, by norm_num⟩
  · exact fun _ => ⟨383, 7, by norm_num⟩
  · exact fun _ => ⟨34673, 41, by norm_num⟩
  · exact fun _ => ⟨227, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases214 (i : ℕ) (lo : 214 ≤ i) (hi : i ≤ 223) : Row i := by
  interval_cases i
  · exact fun _ => ⟨277, 5, by norm_num⟩
  · exact fun _ => ⟨229, 3, by norm_num⟩
  · exact fun _ => ⟨456553, 97, by norm_num⟩
  · exact fun _ => ⟨389, 7, by norm_num⟩
  · exact fun _ => ⟨281, 5, by norm_num⟩
  · exact fun _ => ⟨233, 3, by norm_num⟩
  · exact fun _ => ⟨283, 5, by norm_num⟩
  · exact fun _ => ⟨887, 11, by norm_num⟩
  · exact fun _ => ⟨1321, 13, by norm_num⟩
  · exact fun _ => ⟨102913, 59, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases224 (i : ℕ) (lo : 224 ≤ i) (hi : i ≤ 233) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1654199, 149, by norm_num⟩
  · exact fun _ => ⟨239, 3, by norm_num⟩
  · exact fun _ => ⟨2683, 17, by norm_num⟩
  · exact fun _ => ⟨241, 3, by norm_num⟩
  · exact fun _ => ⟨1327, 13, by norm_num⟩
  · exact fun _ => ⟨401, 7, by norm_num⟩
  · exact fun _ => ⟨293, 5, by norm_num⟩
  · exact fun _ => ⟨4697197, 211, by norm_num⟩
  · exact fun _ => ⟨2689, 17, by norm_num⟩
  · exact fun _ => ⟨6317, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases234 (i : ℕ) (lo : 234 ≤ i) (hi : i ≤ 243) : Row i := by
  interval_cases i
  · exact fun _ => ⟨25561, 37, by norm_num⟩
  · exact fun _ => ⟨15131, 31, by norm_num⟩
  · exact fun _ => ⟨2693, 17, by norm_num⟩
  · exact fun _ => ⟨251, 3, by norm_num⟩
  · exact fun _ => ⟨12433, 29, by norm_num⟩
  · exact fun _ => ⟨6323, 23, by norm_num⟩
  · exact fun _ => ⟨113731, 61, by norm_num⟩
  · exact fun _ => ⟨907, 11, by norm_num⟩
  · exact fun _ => ⟨2699, 17, by norm_num⟩
  · exact fun _ => ⟨257, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases244 (i : ℕ) (lo : 244 ≤ i) (hi : i ≤ 253) : Row i := by
  interval_cases i
  · exact fun _ => ⟨307, 5, by norm_num⟩
  · exact fun _ => ⟨911, 11, by norm_num⟩
  · exact fun _ => ⟨2965117, 181, by norm_num⟩
  · exact fun _ => ⟨419, 7, by norm_num⟩
  · exact fun _ => ⟨311, 5, by norm_num⟩
  · exact fun _ => ⟨263, 3, by norm_num⟩
  · exact fun _ => ⟨313, 5, by norm_num⟩
  · exact fun _ => ⟨52163, 47, by norm_num⟩
  · exact fun _ => ⟨25579, 37, by norm_num⟩
  · exact fun _ => ⟨919, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases254 (i : ℕ) (lo : 254 ≤ i) (hi : i ≤ 263) : Row i := by
  interval_cases i
  · exact fun _ => ⟨317, 5, by norm_num⟩
  · exact fun _ => ⟨269, 3, by norm_num⟩
  · exact fun _ => ⟨2713, 17, by norm_num⟩
  · exact fun _ => ⟨271, 3, by norm_num⟩
  · exact fun _ => ⟨113749, 61, by norm_num⟩
  · exact fun _ => ⟨431, 7, by norm_num⟩
  · exact fun _ => ⟨34721, 41, by norm_num⟩
  · exact fun _ => ⟨433, 7, by norm_num⟩
  · exact fun _ => ⟨1361, 13, by norm_num⟩
  · exact fun _ => ⟨277, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases264 (i : ℕ) (lo : 264 ≤ i) (hi : i ≤ 273) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3594793, 193, by norm_num⟩
  · exact fun _ => ⟨15161, 31, by norm_num⟩
  · exact fun _ => ⟨1285943, 137, by norm_num⟩
  · exact fun _ => ⟨281, 3, by norm_num⟩
  · exact fun _ => ⟨331, 5, by norm_num⟩
  · exact fun _ => ⟨283, 3, by norm_num⟩
  · exact fun _ => ⟨113761, 61, by norm_num⟩
  · exact fun _ => ⟨443, 7, by norm_num⟩
  · exact fun _ => ⟨2729, 17, by norm_num⟩
  · exact fun _ => ⟨246793, 79, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases274 (i : ℕ) (lo : 274 ≤ i) (hi : i ≤ 283) : Row i := by
  interval_cases i
  · exact fun _ => ⟨337, 5, by norm_num⟩
  · exact fun _ => ⟨941, 11, by norm_num⟩
  · exact fun _ => ⟨25603, 37, by norm_num⟩
  · exact fun _ => ⟨449, 7, by norm_num⟩
  · exact fun _ => ⟨12473, 29, by norm_num⟩
  · exact fun _ => ⟨293, 3, by norm_num⟩
  · exact fun _ => ⟨74719, 53, by norm_num⟩
  · exact fun _ => ⟨947, 11, by norm_num⟩
  · exact fun _ => ⟨1381, 13, by norm_num⟩
  · exact fun _ => ⟨6367, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases284 (i : ℕ) (lo : 284 ≤ i) (hi : i ≤ 293) : Row i := by
  interval_cases i
  · exact fun _ => ⟨347, 5, by norm_num⟩
  · exact fun _ => ⟨457, 7, by norm_num⟩
  · exact fun _ => ⟨349, 5, by norm_num⟩
  · exact fun _ => ⟨953, 11, by norm_num⟩
  · exact fun _ => ⟨113779, 61, by norm_num⟩
  · exact fun _ => ⟨461, 7, by norm_num⟩
  · exact fun _ => ⟨353, 5, by norm_num⟩
  · exact fun _ => ⟨463, 7, by norm_num⟩
  · exact fun _ => ⟨2749, 17, by norm_num⟩
  · exact fun _ => ⟨307, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases294 (i : ℕ) (lo : 294 ≤ i) (hi : i ≤ 303) : Row i := by
  interval_cases i
  · exact fun _ => ⟨25621, 37, by norm_num⟩
  · exact fun _ => ⟨467, 7, by norm_num⟩
  · exact fun _ => ⟨359, 5, by norm_num⟩
  · exact fun _ => ⟨311, 3, by norm_num⟩
  · exact fun _ => ⟨34759, 41, by norm_num⟩
  · exact fun _ => ⟨313, 3, by norm_num⟩
  · exact fun _ => ⟨1399, 13, by norm_num⟩
  · exact fun _ => ⟨967, 11, by norm_num⟩
  · exact fun _ => ⟨12497, 29, by norm_num⟩
  · exact fun _ => ⟨317, 3, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 154 ≤ i) (hi : i ≤ 303) : Row i := by
  by_cases hb154 : i ≤ 163
  · exact cases154 i (by omega) hb154
  by_cases hb164 : i ≤ 173
  · exact cases164 i (by omega) hb164
  by_cases hb174 : i ≤ 183
  · exact cases174 i (by omega) hb174
  by_cases hb184 : i ≤ 193
  · exact cases184 i (by omega) hb184
  by_cases hb194 : i ≤ 203
  · exact cases194 i (by omega) hb194
  by_cases hb204 : i ≤ 213
  · exact cases204 i (by omega) hb204
  by_cases hb214 : i ≤ 223
  · exact cases214 i (by omega) hb214
  by_cases hb224 : i ≤ 233
  · exact cases224 i (by omega) hb224
  by_cases hb234 : i ≤ 243
  · exact cases234 i (by omega) hb234
  by_cases hb244 : i ≤ 253
  · exact cases244 i (by omega) hb244
  by_cases hb254 : i ≤ 263
  · exact cases254 i (by omega) hb254
  by_cases hb264 : i ≤ 273
  · exact cases264 i (by omega) hb264
  by_cases hb274 : i ≤ 283
  · exact cases274 i (by omega) hb274
  by_cases hb284 : i ≤ 293
  · exact cases284 i (by omega) hb284
  exact cases294 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a224794_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi ho hc
  obtain ⟨j,hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hc
