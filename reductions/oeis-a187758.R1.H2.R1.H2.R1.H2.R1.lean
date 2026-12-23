import OMAReductions.R_oeis_a187758_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1304 < n ≤ 1454 satisfies the leftover claim of oeis-a187758.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1154 < n ≤ 1304).
  The leftover is every n > 1454.
-/

namespace OMA.R_oeis_a187758_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1305 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1305 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1306 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1307 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1308 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1309 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1310 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1311 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1312 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1313 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1314 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1315 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1316 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1317 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1318 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1319 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1320 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1321 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1322 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1323 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1324 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1325 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1326 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1327 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1328 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨50, 1278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1329 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1330 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1331 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨50, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1332 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1333 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1334 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1335 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1336 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1337 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1338 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1339 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1340 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1341 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1342 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1343 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨97, 1246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1344 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1345 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1346 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨185, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1347 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1348 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨35, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1349 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨188, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1350 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1351 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1352 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1353 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1354 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1355 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1356 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1357 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨35, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1358 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1359 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨67, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1360 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1361 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1362 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨50, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1363 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨50, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1364 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1365 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1366 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1367 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨55, 1312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1368 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1369 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1370 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1371 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1372 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨50, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1373 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1374 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1375 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨53, 1322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1376 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1377 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1378 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1379 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1380 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1381 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1382 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1383 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1384 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨97, 1287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1385 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1386 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1387 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1388 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1389 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1390 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1391 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1392 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1393 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1394 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1395 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1396 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨35, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1397 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1398 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1399 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1400 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1401 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1402 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1403 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1404 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1405 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨113, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1406 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1407 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1408 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1409 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1410 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1411 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1412 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1413 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1414 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1415 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1416 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1417 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1418 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1419 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1420 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1421 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨43, 1378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1422 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨50, 1372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1423 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1424 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1425 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1426 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨113, 1313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1427 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1428 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1429 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1430 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1431 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1432 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1433 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1434 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1435 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1436 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1437 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨55, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1438 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨35, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1439 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1440 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1441 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1442 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1443 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1444 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1445 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1446 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨43, 1403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1447 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1448 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1449 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨67, 1382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1450 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1446, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1451 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1446, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1452 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1453 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1454 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1446, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1305_1324 (n : ℕ) (hlo : 1305 ≤ n) (hhi : n ≤ 1324) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
private theorem exists_block_1325_1344 (n : ℕ) (hlo : 1325 ≤ n) (hhi : n ≤ 1344) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1325
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334
  · exact exists_1335
  · exact exists_1336
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
private theorem exists_block_1345_1364 (n : ℕ) (hlo : 1345 ≤ n) (hhi : n ≤ 1364) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1345
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
private theorem exists_block_1365_1384 (n : ℕ) (hlo : 1365 ≤ n) (hhi : n ≤ 1384) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
  · exact exists_1376
  · exact exists_1377
  · exact exists_1378
  · exact exists_1379
  · exact exists_1380
  · exact exists_1381
  · exact exists_1382
  · exact exists_1383
  · exact exists_1384
private theorem exists_block_1385_1404 (n : ℕ) (hlo : 1385 ≤ n) (hhi : n ≤ 1404) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1385
  · exact exists_1386
  · exact exists_1387
  · exact exists_1388
  · exact exists_1389
  · exact exists_1390
  · exact exists_1391
  · exact exists_1392
  · exact exists_1393
  · exact exists_1394
  · exact exists_1395
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
  · exact exists_1401
  · exact exists_1402
  · exact exists_1403
  · exact exists_1404
private theorem exists_block_1405_1424 (n : ℕ) (hlo : 1405 ≤ n) (hhi : n ≤ 1424) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1405
  · exact exists_1406
  · exact exists_1407
  · exact exists_1408
  · exact exists_1409
  · exact exists_1410
  · exact exists_1411
  · exact exists_1412
  · exact exists_1413
  · exact exists_1414
  · exact exists_1415
  · exact exists_1416
  · exact exists_1417
  · exact exists_1418
  · exact exists_1419
  · exact exists_1420
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
private theorem exists_block_1425_1444 (n : ℕ) (hlo : 1425 ≤ n) (hhi : n ≤ 1444) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1425
  · exact exists_1426
  · exact exists_1427
  · exact exists_1428
  · exact exists_1429
  · exact exists_1430
  · exact exists_1431
  · exact exists_1432
  · exact exists_1433
  · exact exists_1434
  · exact exists_1435
  · exact exists_1436
  · exact exists_1437
  · exact exists_1438
  · exact exists_1439
  · exact exists_1440
  · exact exists_1441
  · exact exists_1442
  · exact exists_1443
  · exact exists_1444
private theorem exists_block_1445_1454 (n : ℕ) (hlo : 1445 ≤ n) (hhi : n ≤ 1454) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1445
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450
  · exact exists_1451
  · exact exists_1452
  · exact exists_1453
  · exact exists_1454

private theorem exists_of_range (n : ℕ) (hn : 1304 < n) (hN : n ≤ 1454) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 1325 with h1325 | h1325
  · exact exists_block_1305_1324 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1325)
  rcases Nat.lt_or_ge n 1345 with h1345 | h1345
  · exact exists_block_1325_1344 n h1325 (Nat.lt_succ_iff.mp h1345)
  rcases Nat.lt_or_ge n 1365 with h1365 | h1365
  · exact exists_block_1345_1364 n h1345 (Nat.lt_succ_iff.mp h1365)
  rcases Nat.lt_or_ge n 1385 with h1385 | h1385
  · exact exists_block_1365_1384 n h1365 (Nat.lt_succ_iff.mp h1385)
  rcases Nat.lt_or_ge n 1405 with h1405 | h1405
  · exact exists_block_1385_1404 n h1385 (Nat.lt_succ_iff.mp h1405)
  rcases Nat.lt_or_ge n 1425 with h1425 | h1425
  · exact exists_block_1405_1424 n h1405 (Nat.lt_succ_iff.mp h1425)
  rcases Nat.lt_or_ge n 1445 with h1445 | h1445
  · exact exists_block_1425_1444 n h1425 (Nat.lt_succ_iff.mp h1445)
  exact exists_block_1445_1454 n h1445 hN

def H1 : Prop :=
  ∀ n : ℕ, 1304 < n → n ≤ 1454 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1454 < n → 4 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a187758_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0
  rcases Nat.lt_or_ge 1454 n with h | h
  · exact h2 n h hx0
  · exact h1 n hl h

end OMA.R_oeis_a187758_R1_H2_R1_H2_R1_H2_R1
