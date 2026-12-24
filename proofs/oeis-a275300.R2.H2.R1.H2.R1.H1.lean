import OMAReductions.R_oeis_a275300_R2_H2_R1_H2_R1

-- Two different cube and fourth-power pairs for each target.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ) → ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 160) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨15, 0, by norm_num⟩, ⟨13, 3, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 4, by decide, ⟨14, 2, by norm_num⟩, ⟨10, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨12, 5, by norm_num⟩, ⟨12, 3, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨11, 6, by norm_num⟩, ⟨9, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 3, 1, 2, by decide, ⟨8, 8, by norm_num⟩, ⟨11, 6, by norm_num⟩⟩
  · exact fun _ => ⟨1, 3, 3, 1, by decide, ⟨8, 8, by norm_num⟩, ⟨9, 7, by norm_num⟩⟩
  · exact fun _ => ⟨2, 1, 2, 3, by decide, ⟨11, 6, by norm_num⟩, ⟨13, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨13, 4, by norm_num⟩, ⟨12, 5, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨13, 4, by norm_num⟩, ⟨12, 5, by norm_num⟩⟩
  · exact fun _ => ⟨0, 4, 2, 0, by decide, ⟨8, 4, by norm_num⟩, ⟨14, 2, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases161 (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 170) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨15, 1, by norm_num⟩, ⟨11, 5, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 1, 1, by decide, ⟨9, 9, by norm_num⟩, ⟨15, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 1, 0, by decide, ⟨10, 8, by norm_num⟩, ⟨9, 9, by norm_num⟩⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨0, 1, 3, 2, by decide, ⟨14, 3, by norm_num⟩, ⟨13, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨15, 1, by norm_num⟩, ⟨11, 0, by norm_num⟩⟩
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨15, 1, by norm_num⟩, ⟨11, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨12, 6, by norm_num⟩, ⟨10, 8, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨12, 6, by norm_num⟩, ⟨10, 8, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨14, 3, by norm_num⟩, ⟨7, 6, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases171 (i : ℕ) (lo : 171 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 1, 2, by decide, ⟨16, 0, by norm_num⟩, ⟨14, 3, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 3, 1, by decide, ⟨16, 0, by norm_num⟩, ⟨13, 3, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨15, 2, by norm_num⟩, ⟨10, 7, by norm_num⟩⟩
  · exact fun _ => ⟨0, 4, 1, 1, by decide, ⟨11, 1, by norm_num⟩, ⟨15, 2, by norm_num⟩⟩
  · exact fun _ => ⟨1, 4, 5, 0, by decide, ⟨11, 1, by norm_num⟩, ⟨5, 5, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 2, 0, by decide, ⟨16, 0, by norm_num⟩, ⟨12, 6, by norm_num⟩⟩
  · exact fun _ => ⟨0, 3, 1, 2, by decide, ⟨15, 0, by norm_num⟩, ⟨16, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨15, 2, by norm_num⟩, ⟨10, 3, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨14, 4, by norm_num⟩, ⟨14, 2, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 1, 3, by decide, ⟨14, 4, by norm_num⟩, ⟨14, 2, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 190) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 2, 1, by decide, ⟨10, 9, by norm_num⟩, ⟨15, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 1, 1, by decide, ⟨16, 1, by norm_num⟩, ⟨10, 9, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 5, 2, by decide, ⟨16, 1, by norm_num⟩, ⟨7, 3, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨14, 4, by norm_num⟩, ⟨8, 6, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨12, 7, by norm_num⟩, ⟨13, 4, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨15, 3, by norm_num⟩, ⟨10, 9, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨15, 3, by norm_num⟩, ⟨10, 9, by norm_num⟩⟩
  · exact fun _ => ⟨3, 1, 3, 3, by decide, ⟨15, 1, by norm_num⟩, ⟨11, 5, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨13, 6, by norm_num⟩, ⟨9, 9, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨12, 7, by norm_num⟩, ⟨12, 1, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases191 (i : ℕ) (lo : 191 ≤ i) (hi : i ≤ 200) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨12, 7, by norm_num⟩, ⟨12, 1, by norm_num⟩⟩
  · exact fun _ => ⟨2, 2, 2, 4, by decide, ⟨14, 4, by norm_num⟩, ⟨8, 6, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 2, 1, by decide, ⟨17, 0, by norm_num⟩, ⟨12, 7, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨14, 5, by norm_num⟩, ⟨13, 6, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨16, 2, by norm_num⟩, ⟨12, 6, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 1, 3, by decide, ⟨16, 2, by norm_num⟩, ⟨12, 6, by norm_num⟩⟩
  · exact fun _ => ⟨2, 1, 2, 3, by decide, ⟨13, 6, by norm_num⟩, ⟨9, 9, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨17, 0, by norm_num⟩, ⟨13, 0, by norm_num⟩⟩
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨17, 0, by norm_num⟩, ⟨13, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨10, 10, by norm_num⟩, ⟨16, 2, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 1, 0, by decide, ⟨15, 4, by norm_num⟩, ⟨10, 10, by norm_num⟩⟩
  · exact fun _ => ⟨0, 4, 1, 1, by decide, ⟨10, 5, by norm_num⟩, ⟨15, 4, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 1, 4, by decide, ⟨12, 8, by norm_num⟩, ⟨10, 5, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 3, 3, by decide, ⟨12, 8, by norm_num⟩, ⟨15, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 3, 2, by decide, ⟨17, 1, by norm_num⟩, ⟨15, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨13, 7, by norm_num⟩, ⟨15, 4, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨13, 7, by norm_num⟩, ⟨15, 4, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 2, 0, by decide, ⟨12, 8, by norm_num⟩, ⟨10, 10, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨16, 3, by norm_num⟩, ⟨16, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 1, 1, by decide, ⟨17, 1, by norm_num⟩, ⟨16, 3, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 220) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨14, 6, by norm_num⟩, ⟨2, 0, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 1, 5, by decide, ⟨14, 6, by norm_num⟩, ⟨2, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 3, 0, 5, by decide, ⟨15, 3, by norm_num⟩, ⟨2, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨16, 3, by norm_num⟩, ⟨9, 7, by norm_num⟩⟩
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨16, 3, by norm_num⟩, ⟨9, 7, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨18, 0, by norm_num⟩, ⟨14, 6, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨15, 5, by norm_num⟩, ⟨3, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 4, by decide, ⟨17, 2, by norm_num⟩, ⟨13, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 5, 1, 0, by decide, ⟨4, 0, by norm_num⟩, ⟨17, 2, by norm_num⟩⟩
  · exact fun _ => ⟨1, 5, 3, 1, by decide, ⟨4, 0, by norm_num⟩, ⟨17, 0, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases221 (i : ℕ) (lo : 221 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨11, 10, by norm_num⟩, ⟨14, 5, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨12, 9, by norm_num⟩, ⟨15, 5, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨12, 9, by norm_num⟩, ⟨15, 5, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 4, by decide, ⟨16, 4, by norm_num⟩, ⟨12, 4, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨13, 8, by norm_num⟩, ⟨5, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨11, 10, by norm_num⟩, ⟨14, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 3, 0, 5, by decide, ⟨10, 10, by norm_num⟩, ⟨4, 2, by norm_num⟩⟩
  · exact fun _ => ⟨1, 3, 1, 5, by decide, ⟨10, 10, by norm_num⟩, ⟨4, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨18, 1, by norm_num⟩, ⟨5, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨13, 8, by norm_num⟩, ⟨13, 3, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨13, 8, by norm_num⟩, ⟨13, 3, by norm_num⟩⟩
  · exact fun _ => ⟨2, 0, 2, 4, by decide, ⟨16, 4, by norm_num⟩, ⟨12, 4, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨17, 3, by norm_num⟩, ⟨13, 7, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨15, 6, by norm_num⟩, ⟨18, 1, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨15, 6, by norm_num⟩, ⟨18, 1, by norm_num⟩⟩
  · exact fun _ => ⟨3, 1, 3, 3, by decide, ⟨16, 3, by norm_num⟩, ⟨16, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 5, 2, 1, by decide, ⟨6, 1, by norm_num⟩, ⟨18, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨17, 3, by norm_num⟩, ⟨12, 5, by norm_num⟩⟩
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨17, 3, by norm_num⟩, ⟨12, 5, by norm_num⟩⟩
  · exact fun _ => ⟨3, 3, 3, 5, by decide, ⟨15, 3, by norm_num⟩, ⟨2, 1, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 250) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨19, 0, by norm_num⟩, ⟨7, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 1, 1, by decide, ⟨11, 11, by norm_num⟩, ⟨19, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨18, 2, by norm_num⟩, ⟨18, 0, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 1, 3, by decide, ⟨18, 2, by norm_num⟩, ⟨18, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨13, 9, by norm_num⟩, ⟨17, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨19, 0, by norm_num⟩, ⟨15, 1, by norm_num⟩⟩
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨19, 0, by norm_num⟩, ⟨15, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨14, 8, by norm_num⟩, ⟨18, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨17, 4, by norm_num⟩, ⟨12, 9, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨13, 9, by norm_num⟩, ⟨14, 3, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases251 (i : ℕ) (lo : 251 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 3, 0, 5, by decide, ⟨16, 4, by norm_num⟩, ⟨8, 0, by norm_num⟩⟩
  · exact fun _ => ⟨1, 3, 1, 5, by decide, ⟨16, 4, by norm_num⟩, ⟨8, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨15, 7, by norm_num⟩, ⟨7, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨19, 1, by norm_num⟩, ⟨17, 4, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨19, 1, by norm_num⟩, ⟨17, 4, by norm_num⟩⟩
  · exact fun _ => ⟨0, 4, 2, 0, by decide, ⟨16, 0, by norm_num⟩, ⟨14, 8, by norm_num⟩⟩
  · exact fun _ => ⟨0, 5, 1, 4, by decide, ⟨8, 1, by norm_num⟩, ⟨16, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨18, 3, by norm_num⟩, ⟨15, 7, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨16, 6, by norm_num⟩, ⟨6, 4, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 1, 5, by decide, ⟨16, 6, by norm_num⟩, ⟨6, 4, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 3, 0, 5, by decide, ⟨15, 6, by norm_num⟩, ⟨7, 3, by norm_num⟩⟩
  · exact fun _ => ⟨1, 3, 1, 5, by decide, ⟨15, 6, by norm_num⟩, ⟨7, 3, by norm_num⟩⟩
  · exact fun _ => ⟨5, 2, 5, 4, by decide, ⟨13, 2, by norm_num⟩, ⟨7, 3, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨16, 6, by norm_num⟩, ⟨14, 4, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 1, 2, by decide, ⟨12, 11, by norm_num⟩, ⟨16, 6, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 4, by decide, ⟨17, 5, by norm_num⟩, ⟨10, 9, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 1, 0, by decide, ⟨20, 0, by norm_num⟩, ⟨17, 5, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 3, 1, by decide, ⟨20, 0, by norm_num⟩, ⟨19, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨19, 2, by norm_num⟩, ⟨11, 11, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨12, 11, by norm_num⟩, ⟨12, 7, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨12, 11, by norm_num⟩, ⟨12, 7, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 2, 2, by decide, ⟨20, 0, by norm_num⟩, ⟨16, 6, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨15, 8, by norm_num⟩, ⟨8, 3, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨19, 2, by norm_num⟩, ⟨13, 6, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨18, 4, by norm_num⟩, ⟨14, 8, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 1, 3, by decide, ⟨18, 4, by norm_num⟩, ⟨14, 8, by norm_num⟩⟩
  · exact fun _ => ⟨0, 5, 2, 1, by decide, ⟨9, 2, by norm_num⟩, ⟨19, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨16, 7, by norm_num⟩, ⟨15, 8, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨16, 7, by norm_num⟩, ⟨15, 8, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨18, 4, by norm_num⟩, ⟨16, 2, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨20, 1, by norm_num⟩, ⟨19, 1, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 1, 3, by decide, ⟨20, 1, by norm_num⟩, ⟨19, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 5, 2, 1, by decide, ⟨8, 4, by norm_num⟩, ⟨18, 4, by norm_num⟩⟩
  · exact fun _ => ⟨1, 5, 3, 5, by decide, ⟨8, 4, by norm_num⟩, ⟨8, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨19, 3, by norm_num⟩, ⟨18, 3, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨20, 1, by norm_num⟩, ⟨15, 4, by norm_num⟩⟩
  · exact fun _ => ⟨1, 2, 1, 4, by decide, ⟨20, 1, by norm_num⟩, ⟨15, 4, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 4, by decide, ⟨12, 12, by norm_num⟩, ⟨12, 8, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨13, 11, by norm_num⟩, ⟨11, 0, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 0, 4, by decide, ⟨19, 3, by norm_num⟩, ⟨17, 1, by norm_num⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact fun _ => ⟨0, 1, 0, 5, by decide, ⟨14, 10, by norm_num⟩, ⟨10, 2, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 1, 5, by decide, ⟨14, 10, by norm_num⟩, ⟨10, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 0, 3, by decide, ⟨18, 5, by norm_num⟩, ⟨17, 5, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨21, 0, by norm_num⟩, ⟨13, 11, by norm_num⟩⟩
  · exact fun _ => ⟨1, 0, 1, 2, by decide, ⟨21, 0, by norm_num⟩, ⟨13, 11, by norm_num⟩⟩
  · exact fun _ => ⟨0, 0, 0, 2, by decide, ⟨20, 2, by norm_num⟩, ⟨14, 10, by norm_num⟩⟩
  · exact fun _ => ⟨0, 5, 1, 0, by decide, ⟨11, 1, by norm_num⟩, ⟨20, 2, by norm_num⟩⟩
  · exact fun _ => ⟨0, 2, 1, 5, by decide, ⟨18, 5, by norm_num⟩, ⟨11, 1, by norm_num⟩⟩
  · exact fun _ => ⟨0, 1, 1, 2, by decide, ⟨16, 8, by norm_num⟩, ⟨18, 5, by norm_num⟩⟩
  · exact fun _ => ⟨1, 1, 3, 1, by decide, ⟨16, 8, by norm_num⟩, ⟨15, 8, by norm_num⟩⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 300) : Row i := by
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
  exact cases291 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a275300_R2_H2_R1_H2_R1.H1 := by
  intro n hl hu
  exact allCases n (by omega) hu
