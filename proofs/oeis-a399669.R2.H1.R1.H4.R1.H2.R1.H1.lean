import OMAReductions.R_oeis_a399669_R2_H1_R1_H4_R1_H2_R1

-- Split twice the successor into primes both above five.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * i + 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15151 (i : ℕ) (lo : 15151 ≤ i) (hi : i ≤ 15165) : Row i := by
  interval_cases i
  · exact ⟨11, 30293, by norm_num⟩
  · exact ⟨13, 30293, by norm_num⟩
  · exact ⟨37, 30271, by norm_num⟩
  · exact ⟨17, 30293, by norm_num⟩
  · exact ⟨19, 30293, by norm_num⟩
  · exact ⟨7, 30307, by norm_num⟩
  · exact ⟨23, 30293, by norm_num⟩
  · exact ⟨11, 30307, by norm_num⟩
  · exact ⟨7, 30313, by norm_num⟩
  · exact ⟨29, 30293, by norm_num⟩
  · exact ⟨11, 30313, by norm_num⟩
  · exact ⟨7, 30319, by norm_num⟩
  · exact ⟨59, 30269, by norm_num⟩
  · exact ⟨7, 30323, by norm_num⟩
  · exact ⟨13, 30319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15166 (i : ℕ) (lo : 15166 ≤ i) (hi : i ≤ 15180) : Row i := by
  interval_cases i
  · exact ⟨11, 30323, by norm_num⟩
  · exact ⟨13, 30323, by norm_num⟩
  · exact ⟨19, 30319, by norm_num⟩
  · exact ⟨17, 30323, by norm_num⟩
  · exact ⟨19, 30323, by norm_num⟩
  · exact ⟨31, 30313, by norm_num⟩
  · exact ⟨23, 30323, by norm_num⟩
  · exact ⟨7, 30341, by norm_num⟩
  · exact ⟨31, 30319, by norm_num⟩
  · exact ⟨11, 30341, by norm_num⟩
  · exact ⟨7, 30347, by norm_num⟩
  · exact ⟨37, 30319, by norm_num⟩
  · exact ⟨11, 30347, by norm_num⟩
  · exact ⟨13, 30347, by norm_num⟩
  · exact ⟨43, 30319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15181 (i : ℕ) (lo : 15181 ≤ i) (hi : i ≤ 15195) : Row i := by
  interval_cases i
  · exact ⟨17, 30347, by norm_num⟩
  · exact ⟨19, 30347, by norm_num⟩
  · exact ⟨61, 30307, by norm_num⟩
  · exact ⟨23, 30347, by norm_num⟩
  · exact ⟨31, 30341, by norm_num⟩
  · exact ⟨7, 30367, by norm_num⟩
  · exact ⟨29, 30347, by norm_num⟩
  · exact ⟨11, 30367, by norm_num⟩
  · exact ⟨13, 30367, by norm_num⟩
  · exact ⟨41, 30341, by norm_num⟩
  · exact ⟨17, 30367, by norm_num⟩
  · exact ⟨19, 30367, by norm_num⟩
  · exact ⟨41, 30347, by norm_num⟩
  · exact ⟨23, 30367, by norm_num⟩
  · exact ⟨73, 30319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15196 (i : ℕ) (lo : 15196 ≤ i) (hi : i ≤ 15210) : Row i := by
  interval_cases i
  · exact ⟨47, 30347, by norm_num⟩
  · exact ⟨7, 30389, by norm_num⟩
  · exact ⟨7, 30391, by norm_num⟩
  · exact ⟨11, 30389, by norm_num⟩
  · exact ⟨11, 30391, by norm_num⟩
  · exact ⟨13, 30391, by norm_num⟩
  · exact ⟨17, 30389, by norm_num⟩
  · exact ⟨17, 30391, by norm_num⟩
  · exact ⟨7, 30403, by norm_num⟩
  · exact ⟨23, 30389, by norm_num⟩
  · exact ⟨11, 30403, by norm_num⟩
  · exact ⟨13, 30403, by norm_num⟩
  · exact ⟨29, 30389, by norm_num⟩
  · exact ⟨17, 30403, by norm_num⟩
  · exact ⟨19, 30403, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15211 (i : ℕ) (lo : 15211 ≤ i) (hi : i ≤ 15225) : Row i := by
  interval_cases i
  · exact ⟨83, 30341, by norm_num⟩
  · exact ⟨23, 30403, by norm_num⟩
  · exact ⟨37, 30391, by norm_num⟩
  · exact ⟨41, 30389, by norm_num⟩
  · exact ⟨29, 30403, by norm_num⟩
  · exact ⟨7, 30427, by norm_num⟩
  · exact ⟨47, 30389, by norm_num⟩
  · exact ⟨7, 30431, by norm_num⟩
  · exact ⟨13, 30427, by norm_num⟩
  · exact ⟨11, 30431, by norm_num⟩
  · exact ⟨13, 30431, by norm_num⟩
  · exact ⟨19, 30427, by norm_num⟩
  · exact ⟨17, 30431, by norm_num⟩
  · exact ⟨19, 30431, by norm_num⟩
  · exact ⟨61, 30391, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15226 (i : ℕ) (lo : 15226 ≤ i) (hi : i ≤ 15240) : Row i := by
  interval_cases i
  · exact ⟨23, 30431, by norm_num⟩
  · exact ⟨7, 30449, by norm_num⟩
  · exact ⟨31, 30427, by norm_num⟩
  · exact ⟨11, 30449, by norm_num⟩
  · exact ⟨13, 30449, by norm_num⟩
  · exact ⟨37, 30427, by norm_num⟩
  · exact ⟨17, 30449, by norm_num⟩
  · exact ⟨19, 30449, by norm_num⟩
  · exact ⟨43, 30427, by norm_num⟩
  · exact ⟨23, 30449, by norm_num⟩
  · exact ⟨7, 30467, by norm_num⟩
  · exact ⟨7, 30469, by norm_num⟩
  · exact ⟨11, 30467, by norm_num⟩
  · exact ⟨11, 30469, by norm_num⟩
  · exact ⟨13, 30469, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15241 (i : ℕ) (lo : 15241 ≤ i) (hi : i ≤ 15255) : Row i := by
  interval_cases i
  · exact ⟨17, 30467, by norm_num⟩
  · exact ⟨17, 30469, by norm_num⟩
  · exact ⟨19, 30469, by norm_num⟩
  · exact ⟨23, 30467, by norm_num⟩
  · exact ⟨23, 30469, by norm_num⟩
  · exact ⟨67, 30427, by norm_num⟩
  · exact ⟨29, 30467, by norm_num⟩
  · exact ⟨7, 30491, by norm_num⟩
  · exact ⟨7, 30493, by norm_num⟩
  · exact ⟨11, 30491, by norm_num⟩
  · exact ⟨7, 30497, by norm_num⟩
  · exact ⟨13, 30493, by norm_num⟩
  · exact ⟨11, 30497, by norm_num⟩
  · exact ⟨13, 30497, by norm_num⟩
  · exact ⟨19, 30493, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15256 (i : ℕ) (lo : 15256 ≤ i) (hi : i ≤ 15270) : Row i := by
  interval_cases i
  · exact ⟨17, 30497, by norm_num⟩
  · exact ⟨7, 30509, by norm_num⟩
  · exact ⟨127, 30391, by norm_num⟩
  · exact ⟨11, 30509, by norm_num⟩
  · exact ⟨13, 30509, by norm_num⟩
  · exact ⟨7, 30517, by norm_num⟩
  · exact ⟨17, 30509, by norm_num⟩
  · exact ⟨11, 30517, by norm_num⟩
  · exact ⟨13, 30517, by norm_num⟩
  · exact ⟨23, 30509, by norm_num⟩
  · exact ⟨17, 30517, by norm_num⟩
  · exact ⟨7, 30529, by norm_num⟩
  · exact ⟨29, 30509, by norm_num⟩
  · exact ⟨11, 30529, by norm_num⟩
  · exact ⟨13, 30529, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15271 (i : ℕ) (lo : 15271 ≤ i) (hi : i ≤ 15285) : Row i := by
  interval_cases i
  · exact ⟨47, 30497, by norm_num⟩
  · exact ⟨7, 30539, by norm_num⟩
  · exact ⟨19, 30529, by norm_num⟩
  · exact ⟨11, 30539, by norm_num⟩
  · exact ⟨13, 30539, by norm_num⟩
  · exact ⟨37, 30517, by norm_num⟩
  · exact ⟨17, 30539, by norm_num⟩
  · exact ⟨19, 30539, by norm_num⟩
  · exact ⟨7, 30553, by norm_num⟩
  · exact ⟨23, 30539, by norm_num⟩
  · exact ⟨7, 30557, by norm_num⟩
  · exact ⟨7, 30559, by norm_num⟩
  · exact ⟨11, 30557, by norm_num⟩
  · exact ⟨11, 30559, by norm_num⟩
  · exact ⟨13, 30559, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15286 (i : ℕ) (lo : 15286 ≤ i) (hi : i ≤ 15300) : Row i := by
  interval_cases i
  · exact ⟨17, 30557, by norm_num⟩
  · exact ⟨17, 30559, by norm_num⟩
  · exact ⟨19, 30559, by norm_num⟩
  · exact ⟨23, 30557, by norm_num⟩
  · exact ⟨23, 30559, by norm_num⟩
  · exact ⟨7, 30577, by norm_num⟩
  · exact ⟨29, 30557, by norm_num⟩
  · exact ⟨11, 30577, by norm_num⟩
  · exact ⟨13, 30577, by norm_num⟩
  · exact ⟨53, 30539, by norm_num⟩
  · exact ⟨17, 30577, by norm_num⟩
  · exact ⟨19, 30577, by norm_num⟩
  · exact ⟨41, 30557, by norm_num⟩
  · exact ⟨7, 30593, by norm_num⟩
  · exact ⟨43, 30559, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15301 (i : ℕ) (lo : 15301 ≤ i) (hi : i ≤ 15315) : Row i := by
  interval_cases i
  · exact ⟨11, 30593, by norm_num⟩
  · exact ⟨13, 30593, by norm_num⟩
  · exact ⟨31, 30577, by norm_num⟩
  · exact ⟨17, 30593, by norm_num⟩
  · exact ⟨19, 30593, by norm_num⟩
  · exact ⟨37, 30577, by norm_num⟩
  · exact ⟨23, 30593, by norm_num⟩
  · exact ⟨41, 30577, by norm_num⟩
  · exact ⟨43, 30577, by norm_num⟩
  · exact ⟨29, 30593, by norm_num⟩
  · exact ⟨31, 30593, by norm_num⟩
  · exact ⟨67, 30559, by norm_num⟩
  · exact ⟨71, 30557, by norm_num⟩
  · exact ⟨37, 30593, by norm_num⟩
  · exact ⟨73, 30559, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15316 (i : ℕ) (lo : 15316 ≤ i) (hi : i ≤ 15330) : Row i := by
  interval_cases i
  · exact ⟨41, 30593, by norm_num⟩
  · exact ⟨43, 30593, by norm_num⟩
  · exact ⟨7, 30631, by norm_num⟩
  · exact ⟨47, 30593, by norm_num⟩
  · exact ⟨11, 30631, by norm_num⟩
  · exact ⟨7, 30637, by norm_num⟩
  · exact ⟨53, 30593, by norm_num⟩
  · exact ⟨11, 30637, by norm_num⟩
  · exact ⟨7, 30643, by norm_num⟩
  · exact ⟨59, 30593, by norm_num⟩
  · exact ⟨11, 30643, by norm_num⟩
  · exact ⟨7, 30649, by norm_num⟩
  · exact ⟨101, 30557, by norm_num⟩
  · exact ⟨11, 30649, by norm_num⟩
  · exact ⟨13, 30649, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15331 (i : ℕ) (lo : 15331 ≤ i) (hi : i ≤ 15345) : Row i := by
  interval_cases i
  · exact ⟨71, 30593, by norm_num⟩
  · exact ⟨17, 30649, by norm_num⟩
  · exact ⟨7, 30661, by norm_num⟩
  · exact ⟨113, 30557, by norm_num⟩
  · exact ⟨11, 30661, by norm_num⟩
  · exact ⟨13, 30661, by norm_num⟩
  · exact ⟨83, 30593, by norm_num⟩
  · exact ⟨7, 30671, by norm_num⟩
  · exact ⟨19, 30661, by norm_num⟩
  · exact ⟨11, 30671, by norm_num⟩
  · exact ⟨7, 30677, by norm_num⟩
  · exact ⟨37, 30649, by norm_num⟩
  · exact ⟨11, 30677, by norm_num⟩
  · exact ⟨13, 30677, by norm_num⟩
  · exact ⟨31, 30661, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15346 (i : ℕ) (lo : 15346 ≤ i) (hi : i ≤ 15360) : Row i := by
  interval_cases i
  · exact ⟨17, 30677, by norm_num⟩
  · exact ⟨7, 30689, by norm_num⟩
  · exact ⟨37, 30661, by norm_num⟩
  · exact ⟨11, 30689, by norm_num⟩
  · exact ⟨13, 30689, by norm_num⟩
  · exact ⟨7, 30697, by norm_num⟩
  · exact ⟨17, 30689, by norm_num⟩
  · exact ⟨11, 30697, by norm_num⟩
  · exact ⟨7, 30703, by norm_num⟩
  · exact ⟨23, 30689, by norm_num⟩
  · exact ⟨7, 30707, by norm_num⟩
  · exact ⟨13, 30703, by norm_num⟩
  · exact ⟨11, 30707, by norm_num⟩
  · exact ⟨7, 30713, by norm_num⟩
  · exact ⟨19, 30703, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15361 (i : ℕ) (lo : 15361 ≤ i) (hi : i ≤ 15375) : Row i := by
  interval_cases i
  · exact ⟨11, 30713, by norm_num⟩
  · exact ⟨13, 30713, by norm_num⟩
  · exact ⟨31, 30697, by norm_num⟩
  · exact ⟨17, 30713, by norm_num⟩
  · exact ⟨19, 30713, by norm_num⟩
  · exact ⟨7, 30727, by norm_num⟩
  · exact ⟨23, 30713, by norm_num⟩
  · exact ⟨11, 30727, by norm_num⟩
  · exact ⟨13, 30727, by norm_num⟩
  · exact ⟨29, 30713, by norm_num⟩
  · exact ⟨17, 30727, by norm_num⟩
  · exact ⟨19, 30727, by norm_num⟩
  · exact ⟨41, 30707, by norm_num⟩
  · exact ⟨23, 30727, by norm_num⟩
  · exact ⟨103, 30649, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15376 (i : ℕ) (lo : 15376 ≤ i) (hi : i ≤ 15390) : Row i := by
  interval_cases i
  · exact ⟨41, 30713, by norm_num⟩
  · exact ⟨29, 30727, by norm_num⟩
  · exact ⟨31, 30727, by norm_num⟩
  · exact ⟨47, 30713, by norm_num⟩
  · exact ⟨59, 30703, by norm_num⟩
  · exact ⟨7, 30757, by norm_num⟩
  · exact ⟨53, 30713, by norm_num⟩
  · exact ⟨11, 30757, by norm_num⟩
  · exact ⟨7, 30763, by norm_num⟩
  · exact ⟨59, 30713, by norm_num⟩
  · exact ⟨11, 30763, by norm_num⟩
  · exact ⟨13, 30763, by norm_num⟩
  · exact ⟨71, 30707, by norm_num⟩
  · exact ⟨7, 30773, by norm_num⟩
  · exact ⟨19, 30763, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15391 (i : ℕ) (lo : 15391 ≤ i) (hi : i ≤ 15405) : Row i := by
  interval_cases i
  · exact ⟨11, 30773, by norm_num⟩
  · exact ⟨13, 30773, by norm_num⟩
  · exact ⟨7, 30781, by norm_num⟩
  · exact ⟨17, 30773, by norm_num⟩
  · exact ⟨11, 30781, by norm_num⟩
  · exact ⟨13, 30781, by norm_num⟩
  · exact ⟨23, 30773, by norm_num⟩
  · exact ⟨17, 30781, by norm_num⟩
  · exact ⟨19, 30781, by norm_num⟩
  · exact ⟨29, 30773, by norm_num⟩
  · exact ⟨23, 30781, by norm_num⟩
  · exact ⟨43, 30763, by norm_num⟩
  · exact ⟨101, 30707, by norm_num⟩
  · exact ⟨7, 30803, by norm_num⟩
  · exact ⟨31, 30781, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15406 (i : ℕ) (lo : 15406 ≤ i) (hi : i ≤ 15420) : Row i := by
  interval_cases i
  · exact ⟨11, 30803, by norm_num⟩
  · exact ⟨7, 30809, by norm_num⟩
  · exact ⟨37, 30781, by norm_num⟩
  · exact ⟨11, 30809, by norm_num⟩
  · exact ⟨13, 30809, by norm_num⟩
  · exact ⟨7, 30817, by norm_num⟩
  · exact ⟨17, 30809, by norm_num⟩
  · exact ⟨11, 30817, by norm_num⟩
  · exact ⟨13, 30817, by norm_num⟩
  · exact ⟨23, 30809, by norm_num⟩
  · exact ⟨17, 30817, by norm_num⟩
  · exact ⟨7, 30829, by norm_num⟩
  · exact ⟨29, 30809, by norm_num⟩
  · exact ⟨11, 30829, by norm_num⟩
  · exact ⟨13, 30829, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15421 (i : ℕ) (lo : 15421 ≤ i) (hi : i ≤ 15435) : Row i := by
  interval_cases i
  · exact ⟨41, 30803, by norm_num⟩
  · exact ⟨7, 30839, by norm_num⟩
  · exact ⟨7, 30841, by norm_num⟩
  · exact ⟨11, 30839, by norm_num⟩
  · exact ⟨11, 30841, by norm_num⟩
  · exact ⟨13, 30841, by norm_num⟩
  · exact ⟨17, 30839, by norm_num⟩
  · exact ⟨7, 30851, by norm_num⟩
  · exact ⟨7, 30853, by norm_num⟩
  · exact ⟨11, 30851, by norm_num⟩
  · exact ⟨11, 30853, by norm_num⟩
  · exact ⟨7, 30859, by norm_num⟩
  · exact ⟨17, 30851, by norm_num⟩
  · exact ⟨11, 30859, by norm_num⟩
  · exact ⟨13, 30859, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases15436 (i : ℕ) (lo : 15436 ≤ i) (hi : i ≤ 15450) : Row i := by
  interval_cases i
  · exact ⟨23, 30851, by norm_num⟩
  · exact ⟨7, 30869, by norm_num⟩
  · exact ⟨7, 30871, by norm_num⟩
  · exact ⟨11, 30869, by norm_num⟩
  · exact ⟨11, 30871, by norm_num⟩
  · exact ⟨13, 30871, by norm_num⟩
  · exact ⟨17, 30869, by norm_num⟩
  · exact ⟨7, 30881, by norm_num⟩
  · exact ⟨19, 30871, by norm_num⟩
  · exact ⟨11, 30881, by norm_num⟩
  · exact ⟨13, 30881, by norm_num⟩
  · exact ⟨37, 30859, by norm_num⟩
  · exact ⟨17, 30881, by norm_num⟩
  · exact ⟨7, 30893, by norm_num⟩
  · exact ⟨31, 30871, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 15151 ≤ i) (hi : i ≤ 15450) : Row i := by
  by_cases hb15151 : i ≤ 15165
  · exact cases15151 i (by omega) hb15151
  by_cases hb15166 : i ≤ 15180
  · exact cases15166 i (by omega) hb15166
  by_cases hb15181 : i ≤ 15195
  · exact cases15181 i (by omega) hb15181
  by_cases hb15196 : i ≤ 15210
  · exact cases15196 i (by omega) hb15196
  by_cases hb15211 : i ≤ 15225
  · exact cases15211 i (by omega) hb15211
  by_cases hb15226 : i ≤ 15240
  · exact cases15226 i (by omega) hb15226
  by_cases hb15241 : i ≤ 15255
  · exact cases15241 i (by omega) hb15241
  by_cases hb15256 : i ≤ 15270
  · exact cases15256 i (by omega) hb15256
  by_cases hb15271 : i ≤ 15285
  · exact cases15271 i (by omega) hb15271
  by_cases hb15286 : i ≤ 15300
  · exact cases15286 i (by omega) hb15286
  by_cases hb15301 : i ≤ 15315
  · exact cases15301 i (by omega) hb15301
  by_cases hb15316 : i ≤ 15330
  · exact cases15316 i (by omega) hb15316
  by_cases hb15331 : i ≤ 15345
  · exact cases15331 i (by omega) hb15331
  by_cases hb15346 : i ≤ 15360
  · exact cases15346 i (by omega) hb15346
  by_cases hb15361 : i ≤ 15375
  · exact cases15361 i (by omega) hb15361
  by_cases hb15376 : i ≤ 15390
  · exact cases15376 i (by omega) hb15376
  by_cases hb15391 : i ≤ 15405
  · exact cases15391 i (by omega) hb15391
  by_cases hb15406 : i ≤ 15420
  · exact cases15406 i (by omega) hb15406
  by_cases hb15421 : i ≤ 15435
  · exact cases15421 i (by omega) hb15421
  exact cases15436 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a399669_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  exact allCases n (by omega) hhi
