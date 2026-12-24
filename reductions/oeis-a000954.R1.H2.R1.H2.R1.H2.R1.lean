import OMAReductions.R_oeis_a000954_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1302 < n ≤ 1452 satisfies the leftover claim of oeis-a000954.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1152 < n ≤ 1302).
  The leftover is every n > 1452.
-/

namespace OMA.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1303 (he : Even 1303) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1303 :=
  absurd he (by decide)
private theorem exists_1304 (he : Even 1304) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1304 :=
  ⟨3, 1301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (he : Even 1305) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1305 :=
  absurd he (by decide)
private theorem exists_1306 (he : Even 1306) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1306 :=
  ⟨3, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (he : Even 1307) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1307 :=
  absurd he (by decide)
private theorem exists_1308 (he : Even 1308) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1308 :=
  ⟨5, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (he : Even 1309) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1309 :=
  absurd he (by decide)
private theorem exists_1310 (he : Even 1310) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1310 :=
  ⟨3, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (he : Even 1311) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1311 :=
  absurd he (by decide)
private theorem exists_1312 (he : Even 1312) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1312 :=
  ⟨5, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (he : Even 1313) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1313 :=
  absurd he (by decide)
private theorem exists_1314 (he : Even 1314) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1314 :=
  ⟨7, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (he : Even 1315) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1315 :=
  absurd he (by decide)
private theorem exists_1316 (he : Even 1316) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1316 :=
  ⟨13, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (he : Even 1317) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1317 :=
  absurd he (by decide)
private theorem exists_1318 (he : Even 1318) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1318 :=
  ⟨11, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (he : Even 1319) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1319 :=
  absurd he (by decide)
private theorem exists_1320 (he : Even 1320) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1320 :=
  ⟨13, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (he : Even 1321) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1321 :=
  absurd he (by decide)
private theorem exists_1322 (he : Even 1322) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1322 :=
  ⟨3, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (he : Even 1323) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1323 :=
  absurd he (by decide)
private theorem exists_1324 (he : Even 1324) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1324 :=
  ⟨3, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (he : Even 1325) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1325 :=
  absurd he (by decide)
private theorem exists_1326 (he : Even 1326) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1326 :=
  ⟨5, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (he : Even 1327) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1327 :=
  absurd he (by decide)
private theorem exists_1328 (he : Even 1328) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1328 :=
  ⟨7, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (he : Even 1329) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1329 :=
  absurd he (by decide)
private theorem exists_1330 (he : Even 1330) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1330 :=
  ⟨3, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (he : Even 1331) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1331 :=
  absurd he (by decide)
private theorem exists_1332 (he : Even 1332) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1332 :=
  ⟨5, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (he : Even 1333) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1333 :=
  absurd he (by decide)
private theorem exists_1334 (he : Even 1334) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1334 :=
  ⟨7, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (he : Even 1335) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1335 :=
  absurd he (by decide)
private theorem exists_1336 (he : Even 1336) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1336 :=
  ⟨17, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (he : Even 1337) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1337 :=
  absurd he (by decide)
private theorem exists_1338 (he : Even 1338) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1338 :=
  ⟨11, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (he : Even 1339) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1339 :=
  absurd he (by decide)
private theorem exists_1340 (he : Even 1340) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1340 :=
  ⟨13, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (he : Even 1341) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1341 :=
  absurd he (by decide)
private theorem exists_1342 (he : Even 1342) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1342 :=
  ⟨23, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (he : Even 1343) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1343 :=
  absurd he (by decide)
private theorem exists_1344 (he : Even 1344) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1344 :=
  ⟨17, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (he : Even 1345) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1345 :=
  absurd he (by decide)
private theorem exists_1346 (he : Even 1346) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1346 :=
  ⟨19, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (he : Even 1347) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1347 :=
  absurd he (by decide)
private theorem exists_1348 (he : Even 1348) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1348 :=
  ⟨29, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (he : Even 1349) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1349 :=
  absurd he (by decide)
private theorem exists_1350 (he : Even 1350) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1350 :=
  ⟨23, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (he : Even 1351) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1351 :=
  absurd he (by decide)
private theorem exists_1352 (he : Even 1352) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1352 :=
  ⟨31, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (he : Even 1353) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1353 :=
  absurd he (by decide)
private theorem exists_1354 (he : Even 1354) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1354 :=
  ⟨47, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (he : Even 1355) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1355 :=
  absurd he (by decide)
private theorem exists_1356 (he : Even 1356) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1356 :=
  ⟨29, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (he : Even 1357) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1357 :=
  absurd he (by decide)
private theorem exists_1358 (he : Even 1358) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1358 :=
  ⟨31, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (he : Even 1359) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1359 :=
  absurd he (by decide)
private theorem exists_1360 (he : Even 1360) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1360 :=
  ⟨41, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (he : Even 1361) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1361 :=
  absurd he (by decide)
private theorem exists_1362 (he : Even 1362) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1362 :=
  ⟨41, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 (he : Even 1363) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1363 :=
  absurd he (by decide)
private theorem exists_1364 (he : Even 1364) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1364 :=
  ⟨3, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (he : Even 1365) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1365 :=
  absurd he (by decide)
private theorem exists_1366 (he : Even 1366) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1366 :=
  ⟨5, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (he : Even 1367) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1367 :=
  absurd he (by decide)
private theorem exists_1368 (he : Even 1368) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1368 :=
  ⟨7, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (he : Even 1369) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1369 :=
  absurd he (by decide)
private theorem exists_1370 (he : Even 1370) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1370 :=
  ⟨3, 1367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (he : Even 1371) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1371 :=
  absurd he (by decide)
private theorem exists_1372 (he : Even 1372) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1372 :=
  ⟨5, 1367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (he : Even 1373) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1373 :=
  absurd he (by decide)
private theorem exists_1374 (he : Even 1374) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1374 :=
  ⟨7, 1367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (he : Even 1375) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1375 :=
  absurd he (by decide)
private theorem exists_1376 (he : Even 1376) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1376 :=
  ⟨3, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 (he : Even 1377) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1377 :=
  absurd he (by decide)
private theorem exists_1378 (he : Even 1378) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1378 :=
  ⟨5, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (he : Even 1379) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1379 :=
  absurd he (by decide)
private theorem exists_1380 (he : Even 1380) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1380 :=
  ⟨7, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (he : Even 1381) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1381 :=
  absurd he (by decide)
private theorem exists_1382 (he : Even 1382) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1382 :=
  ⟨61, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (he : Even 1383) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1383 :=
  absurd he (by decide)
private theorem exists_1384 (he : Even 1384) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1384 :=
  ⟨3, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 (he : Even 1385) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1385 :=
  absurd he (by decide)
private theorem exists_1386 (he : Even 1386) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1386 :=
  ⟨5, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (he : Even 1387) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1387 :=
  absurd he (by decide)
private theorem exists_1388 (he : Even 1388) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1388 :=
  ⟨7, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (he : Even 1389) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1389 :=
  absurd he (by decide)
private theorem exists_1390 (he : Even 1390) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1390 :=
  ⟨17, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (he : Even 1391) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1391 :=
  absurd he (by decide)
private theorem exists_1392 (he : Even 1392) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1392 :=
  ⟨11, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (he : Even 1393) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1393 :=
  absurd he (by decide)
private theorem exists_1394 (he : Even 1394) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1394 :=
  ⟨13, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (he : Even 1395) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1395 :=
  absurd he (by decide)
private theorem exists_1396 (he : Even 1396) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1396 :=
  ⟨23, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (he : Even 1397) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1397 :=
  absurd he (by decide)
private theorem exists_1398 (he : Even 1398) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1398 :=
  ⟨17, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (he : Even 1399) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1399 :=
  absurd he (by decide)
private theorem exists_1400 (he : Even 1400) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1400 :=
  ⟨19, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 (he : Even 1401) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1401 :=
  absurd he (by decide)
private theorem exists_1402 (he : Even 1402) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1402 :=
  ⟨3, 1399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (he : Even 1403) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1403 :=
  absurd he (by decide)
private theorem exists_1404 (he : Even 1404) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1404 :=
  ⟨5, 1399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 (he : Even 1405) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1405 :=
  absurd he (by decide)
private theorem exists_1406 (he : Even 1406) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1406 :=
  ⟨7, 1399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (he : Even 1407) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1407 :=
  absurd he (by decide)
private theorem exists_1408 (he : Even 1408) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1408 :=
  ⟨41, 1367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 (he : Even 1409) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1409 :=
  absurd he (by decide)
private theorem exists_1410 (he : Even 1410) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1410 :=
  ⟨11, 1399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (he : Even 1411) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1411 :=
  absurd he (by decide)
private theorem exists_1412 (he : Even 1412) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1412 :=
  ⟨3, 1409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (he : Even 1413) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1413 :=
  absurd he (by decide)
private theorem exists_1414 (he : Even 1414) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1414 :=
  ⟨5, 1409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (he : Even 1415) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1415 :=
  absurd he (by decide)
private theorem exists_1416 (he : Even 1416) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1416 :=
  ⟨7, 1409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (he : Even 1417) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1417 :=
  absurd he (by decide)
private theorem exists_1418 (he : Even 1418) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1418 :=
  ⟨19, 1399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (he : Even 1419) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1419 :=
  absurd he (by decide)
private theorem exists_1420 (he : Even 1420) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1420 :=
  ⟨11, 1409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 (he : Even 1421) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1421 :=
  absurd he (by decide)
private theorem exists_1422 (he : Even 1422) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1422 :=
  ⟨13, 1409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 (he : Even 1423) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1423 :=
  absurd he (by decide)
private theorem exists_1424 (he : Even 1424) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1424 :=
  ⟨43, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 (he : Even 1425) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1425 :=
  absurd he (by decide)
private theorem exists_1426 (he : Even 1426) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1426 :=
  ⟨3, 1423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 (he : Even 1427) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1427 :=
  absurd he (by decide)
private theorem exists_1428 (he : Even 1428) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1428 :=
  ⟨5, 1423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 (he : Even 1429) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1429 :=
  absurd he (by decide)
private theorem exists_1430 (he : Even 1430) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1430 :=
  ⟨3, 1427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (he : Even 1431) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1431 :=
  absurd he (by decide)
private theorem exists_1432 (he : Even 1432) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1432 :=
  ⟨3, 1429, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 (he : Even 1433) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1433 :=
  absurd he (by decide)
private theorem exists_1434 (he : Even 1434) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1434 :=
  ⟨5, 1429, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (he : Even 1435) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1435 :=
  absurd he (by decide)
private theorem exists_1436 (he : Even 1436) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1436 :=
  ⟨3, 1433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (he : Even 1437) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1437 :=
  absurd he (by decide)
private theorem exists_1438 (he : Even 1438) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1438 :=
  ⟨5, 1433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 (he : Even 1439) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1439 :=
  absurd he (by decide)
private theorem exists_1440 (he : Even 1440) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1440 :=
  ⟨7, 1433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (he : Even 1441) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1441 :=
  absurd he (by decide)
private theorem exists_1442 (he : Even 1442) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1442 :=
  ⟨3, 1439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 (he : Even 1443) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1443 :=
  absurd he (by decide)
private theorem exists_1444 (he : Even 1444) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1444 :=
  ⟨5, 1439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 (he : Even 1445) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1445 :=
  absurd he (by decide)
private theorem exists_1446 (he : Even 1446) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1446 :=
  ⟨7, 1439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 (he : Even 1447) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1447 :=
  absurd he (by decide)
private theorem exists_1448 (he : Even 1448) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1448 :=
  ⟨19, 1429, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 (he : Even 1449) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1449 :=
  absurd he (by decide)
private theorem exists_1450 (he : Even 1450) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1450 :=
  ⟨3, 1447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 (he : Even 1451) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1451 :=
  absurd he (by decide)
private theorem exists_1452 (he : Even 1452) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1452 :=
  ⟨5, 1447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1303_1322 (n : ℕ) (hlo : 1303 ≤ n) (hhi : n ≤ 1322) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1303 he
  · exact exists_1304 he
  · exact exists_1305 he
  · exact exists_1306 he
  · exact exists_1307 he
  · exact exists_1308 he
  · exact exists_1309 he
  · exact exists_1310 he
  · exact exists_1311 he
  · exact exists_1312 he
  · exact exists_1313 he
  · exact exists_1314 he
  · exact exists_1315 he
  · exact exists_1316 he
  · exact exists_1317 he
  · exact exists_1318 he
  · exact exists_1319 he
  · exact exists_1320 he
  · exact exists_1321 he
  · exact exists_1322 he
private theorem exists_block_1323_1342 (n : ℕ) (hlo : 1323 ≤ n) (hhi : n ≤ 1342) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1323 he
  · exact exists_1324 he
  · exact exists_1325 he
  · exact exists_1326 he
  · exact exists_1327 he
  · exact exists_1328 he
  · exact exists_1329 he
  · exact exists_1330 he
  · exact exists_1331 he
  · exact exists_1332 he
  · exact exists_1333 he
  · exact exists_1334 he
  · exact exists_1335 he
  · exact exists_1336 he
  · exact exists_1337 he
  · exact exists_1338 he
  · exact exists_1339 he
  · exact exists_1340 he
  · exact exists_1341 he
  · exact exists_1342 he
private theorem exists_block_1343_1362 (n : ℕ) (hlo : 1343 ≤ n) (hhi : n ≤ 1362) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1343 he
  · exact exists_1344 he
  · exact exists_1345 he
  · exact exists_1346 he
  · exact exists_1347 he
  · exact exists_1348 he
  · exact exists_1349 he
  · exact exists_1350 he
  · exact exists_1351 he
  · exact exists_1352 he
  · exact exists_1353 he
  · exact exists_1354 he
  · exact exists_1355 he
  · exact exists_1356 he
  · exact exists_1357 he
  · exact exists_1358 he
  · exact exists_1359 he
  · exact exists_1360 he
  · exact exists_1361 he
  · exact exists_1362 he
private theorem exists_block_1363_1382 (n : ℕ) (hlo : 1363 ≤ n) (hhi : n ≤ 1382) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1363 he
  · exact exists_1364 he
  · exact exists_1365 he
  · exact exists_1366 he
  · exact exists_1367 he
  · exact exists_1368 he
  · exact exists_1369 he
  · exact exists_1370 he
  · exact exists_1371 he
  · exact exists_1372 he
  · exact exists_1373 he
  · exact exists_1374 he
  · exact exists_1375 he
  · exact exists_1376 he
  · exact exists_1377 he
  · exact exists_1378 he
  · exact exists_1379 he
  · exact exists_1380 he
  · exact exists_1381 he
  · exact exists_1382 he
private theorem exists_block_1383_1402 (n : ℕ) (hlo : 1383 ≤ n) (hhi : n ≤ 1402) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1383 he
  · exact exists_1384 he
  · exact exists_1385 he
  · exact exists_1386 he
  · exact exists_1387 he
  · exact exists_1388 he
  · exact exists_1389 he
  · exact exists_1390 he
  · exact exists_1391 he
  · exact exists_1392 he
  · exact exists_1393 he
  · exact exists_1394 he
  · exact exists_1395 he
  · exact exists_1396 he
  · exact exists_1397 he
  · exact exists_1398 he
  · exact exists_1399 he
  · exact exists_1400 he
  · exact exists_1401 he
  · exact exists_1402 he
private theorem exists_block_1403_1422 (n : ℕ) (hlo : 1403 ≤ n) (hhi : n ≤ 1422) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1403 he
  · exact exists_1404 he
  · exact exists_1405 he
  · exact exists_1406 he
  · exact exists_1407 he
  · exact exists_1408 he
  · exact exists_1409 he
  · exact exists_1410 he
  · exact exists_1411 he
  · exact exists_1412 he
  · exact exists_1413 he
  · exact exists_1414 he
  · exact exists_1415 he
  · exact exists_1416 he
  · exact exists_1417 he
  · exact exists_1418 he
  · exact exists_1419 he
  · exact exists_1420 he
  · exact exists_1421 he
  · exact exists_1422 he
private theorem exists_block_1423_1442 (n : ℕ) (hlo : 1423 ≤ n) (hhi : n ≤ 1442) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1423 he
  · exact exists_1424 he
  · exact exists_1425 he
  · exact exists_1426 he
  · exact exists_1427 he
  · exact exists_1428 he
  · exact exists_1429 he
  · exact exists_1430 he
  · exact exists_1431 he
  · exact exists_1432 he
  · exact exists_1433 he
  · exact exists_1434 he
  · exact exists_1435 he
  · exact exists_1436 he
  · exact exists_1437 he
  · exact exists_1438 he
  · exact exists_1439 he
  · exact exists_1440 he
  · exact exists_1441 he
  · exact exists_1442 he
private theorem exists_block_1443_1452 (n : ℕ) (hlo : 1443 ≤ n) (hhi : n ≤ 1452) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1443 he
  · exact exists_1444 he
  · exact exists_1445 he
  · exact exists_1446 he
  · exact exists_1447 he
  · exact exists_1448 he
  · exact exists_1449 he
  · exact exists_1450 he
  · exact exists_1451 he
  · exact exists_1452 he

private theorem exists_of_range (n : ℕ) (hn : 1302 < n) (hN : n ≤ 1452) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 1323 with h1323 | h1323
  · exact exists_block_1303_1322 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1323) he
  rcases Nat.lt_or_ge n 1343 with h1343 | h1343
  · exact exists_block_1323_1342 n h1323 (Nat.lt_succ_iff.mp h1343) he
  rcases Nat.lt_or_ge n 1363 with h1363 | h1363
  · exact exists_block_1343_1362 n h1343 (Nat.lt_succ_iff.mp h1363) he
  rcases Nat.lt_or_ge n 1383 with h1383 | h1383
  · exact exists_block_1363_1382 n h1363 (Nat.lt_succ_iff.mp h1383) he
  rcases Nat.lt_or_ge n 1403 with h1403 | h1403
  · exact exists_block_1383_1402 n h1383 (Nat.lt_succ_iff.mp h1403) he
  rcases Nat.lt_or_ge n 1423 with h1423 | h1423
  · exact exists_block_1403_1422 n h1403 (Nat.lt_succ_iff.mp h1423) he
  rcases Nat.lt_or_ge n 1443 with h1443 | h1443
  · exact exists_block_1423_1442 n h1423 (Nat.lt_succ_iff.mp h1443) he
  exact exists_block_1443_1452 n h1443 hN he

def H1 : Prop :=
  ∀ n : ℕ, 1302 < n → n ≤ 1452 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 1452 < n → 2 < n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a000954_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0 he
  rcases Nat.lt_or_ge 1452 n with h | h
  · exact h2 n h hx0 he
  · exact h1 n hl h he

end OMA.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1
