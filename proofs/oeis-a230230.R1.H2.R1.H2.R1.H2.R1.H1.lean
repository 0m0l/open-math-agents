import OMAReductions.R_oeis_a230230_R1_H2_R1_H2_R1_H2_R1

-- The witnesses are prime summands of twice the index.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p + q = 2 * i ∧ p.Prime ∧ q.Prime ∧ (3 * p - 10).Prime ∧ (3 * q + 10).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1304 (i : ℕ) (lo : 1304 ≤ i) (hi : i ≤ 1318) : Row i := by
  interval_cases i
  · exact ⟨167, 2441, by norm_num⟩
  · exact ⟨17, 2593, by norm_num⟩
  · exact ⟨19, 2593, by norm_num⟩
  · exact ⟨83, 2531, by norm_num⟩
  · exact ⟨23, 2593, by norm_num⟩
  · exact ⟨61, 2557, by norm_num⟩
  · exact ⟨89, 2531, by norm_num⟩
  · exact ⟨79, 2543, by norm_num⟩
  · exact ⟨31, 2593, by norm_num⟩
  · exact ⟨5, 2621, by norm_num⟩
  · exact ⟨7, 2621, by norm_num⟩
  · exact ⟨37, 2593, by norm_num⟩
  · exact ⟨11, 2621, by norm_num⟩
  · exact ⟨13, 2621, by norm_num⟩
  · exact ⟨79, 2557, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1319 (i : ℕ) (lo : 1319 ≤ i) (hi : i ≤ 1333) : Row i := by
  interval_cases i
  · exact ⟨17, 2621, by norm_num⟩
  · exact ⟨19, 2621, by norm_num⟩
  · exact ⟨439, 2203, by norm_num⟩
  · exact ⟨23, 2621, by norm_num⟩
  · exact ⟨53, 2593, by norm_num⟩
  · exact ⟨397, 2251, by norm_num⟩
  · exact ⟨107, 2543, by norm_num⟩
  · exact ⟨5, 2647, by norm_num⟩
  · exact ⟨7, 2647, by norm_num⟩
  · exact ⟨257, 2399, by norm_num⟩
  · exact ⟨11, 2647, by norm_num⟩
  · exact ⟨13, 2647, by norm_num⟩
  · exact ⟨41, 2621, by norm_num⟩
  · exact ⟨17, 2647, by norm_num⟩
  · exact ⟨19, 2647, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1334 (i : ℕ) (lo : 1334 ≤ i) (hi : i ≤ 1348) : Row i := by
  interval_cases i
  · exact ⟨47, 2621, by norm_num⟩
  · exact ⟨23, 2647, by norm_num⟩
  · exact ⟨79, 2593, by norm_num⟩
  · exact ⟨53, 2621, by norm_num⟩
  · exact ⟨83, 2593, by norm_num⟩
  · exact ⟨31, 2647, by norm_num⟩
  · exact ⟨59, 2621, by norm_num⟩
  · exact ⟨61, 2621, by norm_num⟩
  · exact ⟨37, 2647, by norm_num⟩
  · exact ⟨347, 2339, by norm_num⟩
  · exact ⟨5, 2683, by norm_num⟩
  · exact ⟨7, 2683, by norm_num⟩
  · exact ⟨251, 2441, by norm_num⟩
  · exact ⟨11, 2683, by norm_num⟩
  · exact ⟨13, 2683, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1349 (i : ℕ) (lo : 1349 ≤ i) (hi : i ≤ 1363) : Row i := by
  interval_cases i
  · exact ⟨5, 2693, by norm_num⟩
  · exact ⟨7, 2693, by norm_num⟩
  · exact ⟨19, 2683, by norm_num⟩
  · exact ⟨11, 2693, by norm_num⟩
  · exact ⟨13, 2693, by norm_num⟩
  · exact ⟨61, 2647, by norm_num⟩
  · exact ⟨17, 2693, by norm_num⟩
  · exact ⟨19, 2693, by norm_num⟩
  · exact ⟨31, 2683, by norm_num⟩
  · exact ⟨23, 2693, by norm_num⟩
  · exact ⟨97, 2621, by norm_num⟩
  · exact ⟨37, 2683, by norm_num⟩
  · exact ⟨101, 2621, by norm_num⟩
  · exact ⟨5, 2719, by norm_num⟩
  · exact ⟨7, 2719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1364 (i : ℕ) (lo : 1364 ≤ i) (hi : i ≤ 1378) : Row i := by
  interval_cases i
  · exact ⟨107, 2621, by norm_num⟩
  · exact ⟨11, 2719, by norm_num⟩
  · exact ⟨13, 2719, by norm_num⟩
  · exact ⟨41, 2693, by norm_num⟩
  · exact ⟨17, 2719, by norm_num⟩
  · exact ⟨19, 2719, by norm_num⟩
  · exact ⟨47, 2693, by norm_num⟩
  · exact ⟨23, 2719, by norm_num⟩
  · exact ⟨61, 2683, by norm_num⟩
  · exact ⟨5, 2741, by norm_num⟩
  · exact ⟨7, 2741, by norm_num⟩
  · exact ⟨31, 2719, by norm_num⟩
  · exact ⟨11, 2741, by norm_num⟩
  · exact ⟨13, 2741, by norm_num⟩
  · exact ⟨37, 2719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1379 (i : ℕ) (lo : 1379 ≤ i) (hi : i ≤ 1393) : Row i := by
  interval_cases i
  · exact ⟨5, 2753, by norm_num⟩
  · exact ⟨7, 2753, by norm_num⟩
  · exact ⟨79, 2683, by norm_num⟩
  · exact ⟨11, 2753, by norm_num⟩
  · exact ⟨13, 2753, by norm_num⟩
  · exact ⟨331, 2437, by norm_num⟩
  · exact ⟨17, 2753, by norm_num⟩
  · exact ⟨5, 2767, by norm_num⟩
  · exact ⟨7, 2767, by norm_num⟩
  · exact ⟨23, 2753, by norm_num⟩
  · exact ⟨11, 2767, by norm_num⟩
  · exact ⟨13, 2767, by norm_num⟩
  · exact ⟨41, 2741, by norm_num⟩
  · exact ⟨17, 2767, by norm_num⟩
  · exact ⟨19, 2767, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1394 (i : ℕ) (lo : 1394 ≤ i) (hi : i ≤ 1408) : Row i := by
  interval_cases i
  · exact ⟨47, 2741, by norm_num⟩
  · exact ⟨23, 2767, by norm_num⟩
  · exact ⟨109, 2683, by norm_num⟩
  · exact ⟨5, 2789, by norm_num⟩
  · exact ⟨7, 2789, by norm_num⟩
  · exact ⟨31, 2767, by norm_num⟩
  · exact ⟨11, 2789, by norm_num⟩
  · exact ⟨13, 2789, by norm_num⟩
  · exact ⟨37, 2767, by norm_num⟩
  · exact ⟨17, 2789, by norm_num⟩
  · exact ⟨5, 2803, by norm_num⟩
  · exact ⟨7, 2803, by norm_num⟩
  · exact ⟨23, 2789, by norm_num⟩
  · exact ⟨11, 2803, by norm_num⟩
  · exact ⟨13, 2803, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1409 (i : ℕ) (lo : 1409 ≤ i) (hi : i ≤ 1423) : Row i := by
  interval_cases i
  · exact ⟨479, 2339, by norm_num⟩
  · exact ⟨17, 2803, by norm_num⟩
  · exact ⟨19, 2803, by norm_num⟩
  · exact ⟨5, 2819, by norm_num⟩
  · exact ⟨7, 2819, by norm_num⟩
  · exact ⟨61, 2767, by norm_num⟩
  · exact ⟨11, 2819, by norm_num⟩
  · exact ⟨13, 2819, by norm_num⟩
  · exact ⟨31, 2803, by norm_num⟩
  · exact ⟨17, 2819, by norm_num⟩
  · exact ⟨19, 2819, by norm_num⟩
  · exact ⟨37, 2803, by norm_num⟩
  · exact ⟨5, 2837, by norm_num⟩
  · exact ⟨7, 2837, by norm_num⟩
  · exact ⟨79, 2767, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1424 (i : ℕ) (lo : 1424 ≤ i) (hi : i ≤ 1438) : Row i := by
  interval_cases i
  · exact ⟨5, 2843, by norm_num⟩
  · exact ⟨7, 2843, by norm_num⟩
  · exact ⟨331, 2521, by norm_num⟩
  · exact ⟨11, 2843, by norm_num⟩
  · exact ⟨5, 2851, by norm_num⟩
  · exact ⟨7, 2851, by norm_num⟩
  · exact ⟨17, 2843, by norm_num⟩
  · exact ⟨5, 2857, by norm_num⟩
  · exact ⟨7, 2857, by norm_num⟩
  · exact ⟨23, 2843, by norm_num⟩
  · exact ⟨11, 2857, by norm_num⟩
  · exact ⟨13, 2857, by norm_num⟩
  · exact ⟨53, 2819, by norm_num⟩
  · exact ⟨17, 2857, by norm_num⟩
  · exact ⟨19, 2857, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1439 (i : ℕ) (lo : 1439 ≤ i) (hi : i ≤ 1453) : Row i := by
  interval_cases i
  · exact ⟨41, 2837, by norm_num⟩
  · exact ⟨23, 2857, by norm_num⟩
  · exact ⟨31, 2851, by norm_num⟩
  · exact ⟨5, 2879, by norm_num⟩
  · exact ⟨7, 2879, by norm_num⟩
  · exact ⟨31, 2857, by norm_num⟩
  · exact ⟨11, 2879, by norm_num⟩
  · exact ⟨13, 2879, by norm_num⟩
  · exact ⟨37, 2857, by norm_num⟩
  · exact ⟨17, 2879, by norm_num⟩
  · exact ⟨19, 2879, by norm_num⟩
  · exact ⟨97, 2803, by norm_num⟩
  · exact ⟨23, 2879, by norm_num⟩
  · exact ⟨47, 2857, by norm_num⟩
  · exact ⟨223, 2683, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1454 (i : ℕ) (lo : 1454 ≤ i) (hi : i ≤ 1468) : Row i := by
  interval_cases i
  · exact ⟨5, 2903, by norm_num⟩
  · exact ⟨7, 2903, by norm_num⟩
  · exact ⟨61, 2851, by norm_num⟩
  · exact ⟨5, 2909, by norm_num⟩
  · exact ⟨7, 2909, by norm_num⟩
  · exact ⟨61, 2857, by norm_num⟩
  · exact ⟨11, 2909, by norm_num⟩
  · exact ⟨5, 2917, by norm_num⟩
  · exact ⟨7, 2917, by norm_num⟩
  · exact ⟨17, 2909, by norm_num⟩
  · exact ⟨11, 2917, by norm_num⟩
  · exact ⟨13, 2917, by norm_num⟩
  · exact ⟨23, 2909, by norm_num⟩
  · exact ⟨17, 2917, by norm_num⟩
  · exact ⟨19, 2917, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1469 (i : ℕ) (lo : 1469 ≤ i) (hi : i ≤ 1483) : Row i := by
  interval_cases i
  · exact ⟨59, 2879, by norm_num⟩
  · exact ⟨23, 2917, by norm_num⟩
  · exact ⟨223, 2719, by norm_num⟩
  · exact ⟨41, 2903, by norm_num⟩
  · exact ⟨37, 2909, by norm_num⟩
  · exact ⟨31, 2917, by norm_num⟩
  · exact ⟨41, 2909, by norm_num⟩
  · exact ⟨101, 2851, by norm_num⟩
  · exact ⟨37, 2917, by norm_num⟩
  · exact ⟨47, 2909, by norm_num⟩
  · exact ⟨41, 2917, by norm_num⟩
  · exact ⟨109, 2851, by norm_num⟩
  · exact ⟨53, 2909, by norm_num⟩
  · exact ⟨47, 2917, by norm_num⟩
  · exact ⟨109, 2857, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1484 (i : ℕ) (lo : 1484 ≤ i) (hi : i ≤ 1498) : Row i := by
  interval_cases i
  · exact ⟨59, 2909, by norm_num⟩
  · exact ⟨53, 2917, by norm_num⟩
  · exact ⟨751, 2221, by norm_num⟩
  · exact ⟨131, 2843, by norm_num⟩
  · exact ⟨5, 2971, by norm_num⟩
  · exact ⟨7, 2971, by norm_num⟩
  · exact ⟨101, 2879, by norm_num⟩
  · exact ⟨11, 2971, by norm_num⟩
  · exact ⟨13, 2971, by norm_num⟩
  · exact ⟨83, 2903, by norm_num⟩
  · exact ⟨17, 2971, by norm_num⟩
  · exact ⟨19, 2971, by norm_num⟩
  · exact ⟨83, 2909, by norm_num⟩
  · exact ⟨23, 2971, by norm_num⟩
  · exact ⟨79, 2917, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1499 (i : ℕ) (lo : 1499 ≤ i) (hi : i ≤ 1513) : Row i := by
  interval_cases i
  · exact ⟨89, 2909, by norm_num⟩
  · exact ⟨83, 2917, by norm_num⟩
  · exact ⟨31, 2971, by norm_num⟩
  · exact ⟨5, 2999, by norm_num⟩
  · exact ⟨5, 3001, by norm_num⟩
  · exact ⟨7, 3001, by norm_num⟩
  · exact ⟨11, 2999, by norm_num⟩
  · exact ⟨11, 3001, by norm_num⟩
  · exact ⟨13, 3001, by norm_num⟩
  · exact ⟨5, 3011, by norm_num⟩
  · exact ⟨7, 3011, by norm_num⟩
  · exact ⟨19, 3001, by norm_num⟩
  · exact ⟨11, 3011, by norm_num⟩
  · exact ⟨5, 3019, by norm_num⟩
  · exact ⟨7, 3019, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1514 (i : ℕ) (lo : 1514 ≤ i) (hi : i ≤ 1528) : Row i := by
  interval_cases i
  · exact ⟨17, 3011, by norm_num⟩
  · exact ⟨11, 3019, by norm_num⟩
  · exact ⟨13, 3019, by norm_num⟩
  · exact ⟨23, 3011, by norm_num⟩
  · exact ⟨17, 3019, by norm_num⟩
  · exact ⟨19, 3019, by norm_num⟩
  · exact ⟨41, 2999, by norm_num⟩
  · exact ⟨23, 3019, by norm_num⟩
  · exact ⟨193, 2851, by norm_num⟩
  · exact ⟨5, 3041, by norm_num⟩
  · exact ⟨7, 3041, by norm_num⟩
  · exact ⟨31, 3019, by norm_num⟩
  · exact ⟨11, 3041, by norm_num⟩
  · exact ⟨5, 3049, by norm_num⟩
  · exact ⟨7, 3049, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1529 (i : ℕ) (lo : 1529 ≤ i) (hi : i ≤ 1543) : Row i := by
  interval_cases i
  · exact ⟨17, 3041, by norm_num⟩
  · exact ⟨11, 3049, by norm_num⟩
  · exact ⟨13, 3049, by norm_num⟩
  · exact ⟨23, 3041, by norm_num⟩
  · exact ⟨17, 3049, by norm_num⟩
  · exact ⟨19, 3049, by norm_num⟩
  · exact ⟨59, 3011, by norm_num⟩
  · exact ⟨23, 3049, by norm_num⟩
  · exact ⟨157, 2917, by norm_num⟩
  · exact ⟨167, 2909, by norm_num⟩
  · exact ⟨37, 3041, by norm_num⟩
  · exact ⟨31, 3049, by norm_num⟩
  · exact ⟨41, 3041, by norm_num⟩
  · exact ⟨83, 3001, by norm_num⟩
  · exact ⟨37, 3049, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1544 (i : ℕ) (lo : 1544 ≤ i) (hi : i ≤ 1558) : Row i := by
  interval_cases i
  · exact ⟨47, 3041, by norm_num⟩
  · exact ⟨41, 3049, by norm_num⟩
  · exact ⟨373, 2719, by norm_num⟩
  · exact ⟨5, 3089, by norm_num⟩
  · exact ⟨7, 3089, by norm_num⟩
  · exact ⟨79, 3019, by norm_num⟩
  · exact ⟨11, 3089, by norm_num⟩
  · exact ⟨13, 3089, by norm_num⟩
  · exact ⟨457, 2647, by norm_num⟩
  · exact ⟨17, 3089, by norm_num⟩
  · exact ⟨19, 3089, by norm_num⟩
  · exact ⟨61, 3049, by norm_num⟩
  · exact ⟨23, 3089, by norm_num⟩
  · exact ⟨5, 3109, by norm_num⟩
  · exact ⟨7, 3109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1559 (i : ℕ) (lo : 1559 ≤ i) (hi : i ≤ 1573) : Row i := by
  interval_cases i
  · exact ⟨107, 3011, by norm_num⟩
  · exact ⟨11, 3109, by norm_num⟩
  · exact ⟨13, 3109, by norm_num⟩
  · exact ⟨83, 3041, by norm_num⟩
  · exact ⟨17, 3109, by norm_num⟩
  · exact ⟨19, 3109, by norm_num⟩
  · exact ⟨41, 3089, by norm_num⟩
  · exact ⟨23, 3109, by norm_num⟩
  · exact ⟨163, 2971, by norm_num⟩
  · exact ⟨47, 3089, by norm_num⟩
  · exact ⟨89, 3049, by norm_num⟩
  · exact ⟨31, 3109, by norm_num⟩
  · exact ⟨5, 3137, by norm_num⟩
  · exact ⟨7, 3137, by norm_num⟩
  · exact ⟨37, 3109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1574 (i : ℕ) (lo : 1574 ≤ i) (hi : i ≤ 1588) : Row i := by
  interval_cases i
  · exact ⟨11, 3137, by norm_num⟩
  · exact ⟨13, 3137, by norm_num⟩
  · exact ⟨151, 3001, by norm_num⟩
  · exact ⟨17, 3137, by norm_num⟩
  · exact ⟨19, 3137, by norm_num⟩
  · exact ⟨109, 3049, by norm_num⟩
  · exact ⟨23, 3137, by norm_num⟩
  · exact ⟨53, 3109, by norm_num⟩
  · exact ⟨163, 3001, by norm_num⟩
  · exact ⟨167, 2999, by norm_num⟩
  · exact ⟨31, 3137, by norm_num⟩
  · exact ⟨61, 3109, by norm_num⟩
  · exact ⟨5, 3167, by norm_num⟩
  · exact ⟨7, 3167, by norm_num⟩
  · exact ⟨67, 3109, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1589 (i : ℕ) (lo : 1589 ≤ i) (hi : i ≤ 1603) : Row i := by
  interval_cases i
  · exact ⟨11, 3167, by norm_num⟩
  · exact ⟨13, 3167, by norm_num⟩
  · exact ⟨163, 3019, by norm_num⟩
  · exact ⟨17, 3167, by norm_num⟩
  · exact ⟨19, 3167, by norm_num⟩
  · exact ⟨79, 3109, by norm_num⟩
  · exact ⟨23, 3167, by norm_num⟩
  · exact ⟨83, 3109, by norm_num⟩
  · exact ⟨193, 3001, by norm_num⟩
  · exact ⟨59, 3137, by norm_num⟩
  · exact ⟨31, 3167, by norm_num⟩
  · exact ⟨151, 3049, by norm_num⟩
  · exact ⟨191, 3011, by norm_num⟩
  · exact ⟨37, 3167, by norm_num⟩
  · exact ⟨97, 3109, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1304 ≤ i) (hi : i ≤ 1603) : Row i := by
  by_cases hb1304 : i ≤ 1318
  · exact cases1304 i (by omega) hb1304
  by_cases hb1319 : i ≤ 1333
  · exact cases1319 i (by omega) hb1319
  by_cases hb1334 : i ≤ 1348
  · exact cases1334 i (by omega) hb1334
  by_cases hb1349 : i ≤ 1363
  · exact cases1349 i (by omega) hb1349
  by_cases hb1364 : i ≤ 1378
  · exact cases1364 i (by omega) hb1364
  by_cases hb1379 : i ≤ 1393
  · exact cases1379 i (by omega) hb1379
  by_cases hb1394 : i ≤ 1408
  · exact cases1394 i (by omega) hb1394
  by_cases hb1409 : i ≤ 1423
  · exact cases1409 i (by omega) hb1409
  by_cases hb1424 : i ≤ 1438
  · exact cases1424 i (by omega) hb1424
  by_cases hb1439 : i ≤ 1453
  · exact cases1439 i (by omega) hb1439
  by_cases hb1454 : i ≤ 1468
  · exact cases1454 i (by omega) hb1454
  by_cases hb1469 : i ≤ 1483
  · exact cases1469 i (by omega) hb1469
  by_cases hb1484 : i ≤ 1498
  · exact cases1484 i (by omega) hb1484
  by_cases hb1499 : i ≤ 1513
  · exact cases1499 i (by omega) hb1499
  by_cases hb1514 : i ≤ 1528
  · exact cases1514 i (by omega) hb1514
  by_cases hb1529 : i ≤ 1543
  · exact cases1529 i (by omega) hb1529
  by_cases hb1544 : i ≤ 1558
  · exact cases1544 i (by omega) hb1544
  by_cases hb1559 : i ≤ 1573
  · exact cases1559 i (by omega) hb1559
  by_cases hb1574 : i ≤ 1588
  · exact cases1574 i (by omega) hb1574
  exact cases1589 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a230230_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
