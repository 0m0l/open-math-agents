import OMAReductions.R_oeis_a220272_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1300 < n ≤ 1450 satisfies the leftover claim of oeis-a220272.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1150 < n ≤ 1300).
  The leftover is every n > 1450.
-/

namespace OMA.R_oeis_a220272_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1301 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1301 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨10, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1302 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1303 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨11, 1182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1304 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1305 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1306 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1305, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1307 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 1226, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1308 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1309 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1310 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1311 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1312 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1313 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1314 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1305, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1315 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1316 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1317 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1318 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1319 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 1238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1320 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨17, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1321 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1322 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1323 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1314, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1324 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1325 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1326 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1327 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1328 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨13, 1159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1329 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1330 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1331 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1330, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1332 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1333 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1334 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1335 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1336 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1337 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1338 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨33, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1339 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1340 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1341 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1342 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1343 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1344 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1345 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1346 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1345, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1347 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1348 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1349 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1350 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1351 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1352 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1353 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1354 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1355 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1354, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1356 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1357 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1358 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1359 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1355, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1360 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1361 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1362 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1358, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1363 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1354, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1364 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨13, 1195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1365 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1366 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1367 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1366, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1368 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨21, 927, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1369 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨8, 1305, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1370 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1354, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1371 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1362, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1372 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1373 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨15, 1148, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1374 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1375 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1376 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1377 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1378 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1379 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1380 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1376, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1381 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1382 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1383 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1374, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1384 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1385 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1384, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1386 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1387 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1388 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1389 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨12, 1245, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1390 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1391 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1392 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1393 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1368, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1394 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1395 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1391, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1396 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1397 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1396, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1398 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1399 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1400 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1401 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1376, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1402 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1403 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1402, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1404 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1405 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1406 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1407 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1408 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1409 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨22, 925, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1410 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1411 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1412 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1413 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1404, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1414 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1415 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1416 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1417 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1413, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1418 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1419 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1415, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1420 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1421 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1422 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1423 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1422, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1424 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1425 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1426 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1427 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1428 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1429 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1430 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1431 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨8, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1432 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1433 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1434 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨15, 1209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1435 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1436 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1387, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1437 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1438 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1439 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1440 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1436, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1441 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1440, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1442 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1443 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1444 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1435, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1445 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1444, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1446 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨8, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1447 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1448 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1449 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1445, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1450 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1301_1320 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1320) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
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
private theorem exists_block_1321_1340 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1340) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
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
private theorem exists_block_1341_1360 (n : ℕ) (hlo : 1341 ≤ n) (hhi : n ≤ 1360) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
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
private theorem exists_block_1361_1380 (n : ℕ) (hlo : 1361 ≤ n) (hhi : n ≤ 1380) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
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
private theorem exists_block_1381_1400 (n : ℕ) (hlo : 1381 ≤ n) (hhi : n ≤ 1400) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1381
  · exact exists_1382
  · exact exists_1383
  · exact exists_1384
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
private theorem exists_block_1401_1420 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1420) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1401
  · exact exists_1402
  · exact exists_1403
  · exact exists_1404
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
private theorem exists_block_1421_1440 (n : ℕ) (hlo : 1421 ≤ n) (hhi : n ≤ 1440) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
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
private theorem exists_block_1441_1450 (n : ℕ) (hlo : 1441 ≤ n) (hhi : n ≤ 1450) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1441
  · exact exists_1442
  · exact exists_1443
  · exact exists_1444
  · exact exists_1445
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450

private theorem exists_of_range (n : ℕ) (hn : 1300 < n) (hN : n ≤ 1450) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  rcases Nat.lt_or_ge n 1321 with h1321 | h1321
  · exact exists_block_1301_1320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1321)
  rcases Nat.lt_or_ge n 1341 with h1341 | h1341
  · exact exists_block_1321_1340 n h1321 (Nat.lt_succ_iff.mp h1341)
  rcases Nat.lt_or_ge n 1361 with h1361 | h1361
  · exact exists_block_1341_1360 n h1341 (Nat.lt_succ_iff.mp h1361)
  rcases Nat.lt_or_ge n 1381 with h1381 | h1381
  · exact exists_block_1361_1380 n h1361 (Nat.lt_succ_iff.mp h1381)
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact exists_block_1381_1400 n h1381 (Nat.lt_succ_iff.mp h1401)
  rcases Nat.lt_or_ge n 1421 with h1421 | h1421
  · exact exists_block_1401_1420 n h1401 (Nat.lt_succ_iff.mp h1421)
  rcases Nat.lt_or_ge n 1441 with h1441 | h1441
  · exact exists_block_1421_1440 n h1421 (Nat.lt_succ_iff.mp h1441)
  exact exists_block_1441_1450 n h1441 hN

def H1 : Prop :=
  ∀ n : ℕ, 1300 < n → n ≤ 1450 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1450 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a220272_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1450 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a220272_R1_H2_R1_H2_R1_H2_R1
