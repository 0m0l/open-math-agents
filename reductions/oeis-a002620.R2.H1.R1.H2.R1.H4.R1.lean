import OMAReductions.R_oeis_a002620_R2_H1_R1_H2_R1
import Mathlib

/-
  Every m with 1351 ≤ m ≤ 1500: there is a prime p with m·m < p < m·m + m.
  The leftover is every m > 1500.
-/

namespace OMA.R_oeis_a002620_R2_H1_R1_H2_R1_H4_R1

private theorem exists_1351 : ∃ p : ℕ, p.Prime ∧ 1351 * 1351 < p ∧ p < 1351 * 1351 + 1351 :=
  ⟨1825207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ p : ℕ, p.Prime ∧ 1352 * 1352 < p ∧ p < 1352 * 1352 + 1352 :=
  ⟨1827929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ p : ℕ, p.Prime ∧ 1353 * 1353 < p ∧ p < 1353 * 1353 + 1353 :=
  ⟨1830613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ p : ℕ, p.Prime ∧ 1354 * 1354 < p ∧ p < 1354 * 1354 + 1354 :=
  ⟨1833317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ p : ℕ, p.Prime ∧ 1355 * 1355 < p ∧ p < 1355 * 1355 + 1355 :=
  ⟨1836031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ p : ℕ, p.Prime ∧ 1356 * 1356 < p ∧ p < 1356 * 1356 + 1356 :=
  ⟨1838741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ p : ℕ, p.Prime ∧ 1357 * 1357 < p ∧ p < 1357 * 1357 + 1357 :=
  ⟨1841473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ p : ℕ, p.Prime ∧ 1358 * 1358 < p ∧ p < 1358 * 1358 + 1358 :=
  ⟨1844179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ p : ℕ, p.Prime ∧ 1359 * 1359 < p ∧ p < 1359 * 1359 + 1359 :=
  ⟨1846903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ p : ℕ, p.Prime ∧ 1360 * 1360 < p ∧ p < 1360 * 1360 + 1360 :=
  ⟨1849609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ p : ℕ, p.Prime ∧ 1361 * 1361 < p ∧ p < 1361 * 1361 + 1361 :=
  ⟨1852327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ p : ℕ, p.Prime ∧ 1362 * 1362 < p ∧ p < 1362 * 1362 + 1362 :=
  ⟨1855093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ p : ℕ, p.Prime ∧ 1363 * 1363 < p ∧ p < 1363 * 1363 + 1363 :=
  ⟨1857773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ p : ℕ, p.Prime ∧ 1364 * 1364 < p ∧ p < 1364 * 1364 + 1364 :=
  ⟨1860503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ p : ℕ, p.Prime ∧ 1365 * 1365 < p ∧ p < 1365 * 1365 + 1365 :=
  ⟨1863229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ p : ℕ, p.Prime ∧ 1366 * 1366 < p ∧ p < 1366 * 1366 + 1366 :=
  ⟨1865957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ p : ℕ, p.Prime ∧ 1367 * 1367 < p ∧ p < 1367 * 1367 + 1367 :=
  ⟨1868693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ p : ℕ, p.Prime ∧ 1368 * 1368 < p ∧ p < 1368 * 1368 + 1368 :=
  ⟨1871437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ p : ℕ, p.Prime ∧ 1369 * 1369 < p ∧ p < 1369 * 1369 + 1369 :=
  ⟨1874177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ p : ℕ, p.Prime ∧ 1370 * 1370 < p ∧ p < 1370 * 1370 + 1370 :=
  ⟨1876949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ p : ℕ, p.Prime ∧ 1371 * 1371 < p ∧ p < 1371 * 1371 + 1371 :=
  ⟨1879643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ p : ℕ, p.Prime ∧ 1372 * 1372 < p ∧ p < 1372 * 1372 + 1372 :=
  ⟨1882403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ p : ℕ, p.Prime ∧ 1373 * 1373 < p ∧ p < 1373 * 1373 + 1373 :=
  ⟨1885151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ p : ℕ, p.Prime ∧ 1374 * 1374 < p ∧ p < 1374 * 1374 + 1374 :=
  ⟨1887877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ p : ℕ, p.Prime ∧ 1375 * 1375 < p ∧ p < 1375 * 1375 + 1375 :=
  ⟨1890631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ p : ℕ, p.Prime ∧ 1376 * 1376 < p ∧ p < 1376 * 1376 + 1376 :=
  ⟨1893377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ p : ℕ, p.Prime ∧ 1377 * 1377 < p ∧ p < 1377 * 1377 + 1377 :=
  ⟨1896133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ p : ℕ, p.Prime ∧ 1378 * 1378 < p ∧ p < 1378 * 1378 + 1378 :=
  ⟨1898887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ p : ℕ, p.Prime ∧ 1379 * 1379 < p ∧ p < 1379 * 1379 + 1379 :=
  ⟨1901651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ p : ℕ, p.Prime ∧ 1380 * 1380 < p ∧ p < 1380 * 1380 + 1380 :=
  ⟨1904407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ p : ℕ, p.Prime ∧ 1381 * 1381 < p ∧ p < 1381 * 1381 + 1381 :=
  ⟨1907189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ p : ℕ, p.Prime ∧ 1382 * 1382 < p ∧ p < 1382 * 1382 + 1382 :=
  ⟨1909927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ p : ℕ, p.Prime ∧ 1383 * 1383 < p ∧ p < 1383 * 1383 + 1383 :=
  ⟨1912693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ p : ℕ, p.Prime ∧ 1384 * 1384 < p ∧ p < 1384 * 1384 + 1384 :=
  ⟨1915469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ p : ℕ, p.Prime ∧ 1385 * 1385 < p ∧ p < 1385 * 1385 + 1385 :=
  ⟨1918237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ p : ℕ, p.Prime ∧ 1386 * 1386 < p ∧ p < 1386 * 1386 + 1386 :=
  ⟨1921013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ p : ℕ, p.Prime ∧ 1387 * 1387 < p ∧ p < 1387 * 1387 + 1387 :=
  ⟨1923781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ p : ℕ, p.Prime ∧ 1388 * 1388 < p ∧ p < 1388 * 1388 + 1388 :=
  ⟨1926569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ p : ℕ, p.Prime ∧ 1389 * 1389 < p ∧ p < 1389 * 1389 + 1389 :=
  ⟨1929329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ p : ℕ, p.Prime ∧ 1390 * 1390 < p ∧ p < 1390 * 1390 + 1390 :=
  ⟨1932107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ p : ℕ, p.Prime ∧ 1391 * 1391 < p ∧ p < 1391 * 1391 + 1391 :=
  ⟨1934887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ p : ℕ, p.Prime ∧ 1392 * 1392 < p ∧ p < 1392 * 1392 + 1392 :=
  ⟨1937699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ p : ℕ, p.Prime ∧ 1393 * 1393 < p ∧ p < 1393 * 1393 + 1393 :=
  ⟨1940453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ p : ℕ, p.Prime ∧ 1394 * 1394 < p ∧ p < 1394 * 1394 + 1394 :=
  ⟨1943237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ p : ℕ, p.Prime ∧ 1395 * 1395 < p ∧ p < 1395 * 1395 + 1395 :=
  ⟨1946029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ p : ℕ, p.Prime ∧ 1396 * 1396 < p ∧ p < 1396 * 1396 + 1396 :=
  ⟨1948847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ p : ℕ, p.Prime ∧ 1397 * 1397 < p ∧ p < 1397 * 1397 + 1397 :=
  ⟨1951627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ p : ℕ, p.Prime ∧ 1398 * 1398 < p ∧ p < 1398 * 1398 + 1398 :=
  ⟨1954411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ p : ℕ, p.Prime ∧ 1399 * 1399 < p ∧ p < 1399 * 1399 + 1399 :=
  ⟨1957243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ p : ℕ, p.Prime ∧ 1400 * 1400 < p ∧ p < 1400 * 1400 + 1400 :=
  ⟨1960009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ p : ℕ, p.Prime ∧ 1401 * 1401 < p ∧ p < 1401 * 1401 + 1401 :=
  ⟨1962809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ p : ℕ, p.Prime ∧ 1402 * 1402 < p ∧ p < 1402 * 1402 + 1402 :=
  ⟨1965619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ p : ℕ, p.Prime ∧ 1403 * 1403 < p ∧ p < 1403 * 1403 + 1403 :=
  ⟨1968427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ p : ℕ, p.Prime ∧ 1404 * 1404 < p ∧ p < 1404 * 1404 + 1404 :=
  ⟨1971241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ p : ℕ, p.Prime ∧ 1405 * 1405 < p ∧ p < 1405 * 1405 + 1405 :=
  ⟨1974029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ p : ℕ, p.Prime ∧ 1406 * 1406 < p ∧ p < 1406 * 1406 + 1406 :=
  ⟨1976837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ p : ℕ, p.Prime ∧ 1407 * 1407 < p ∧ p < 1407 * 1407 + 1407 :=
  ⟨1979683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ p : ℕ, p.Prime ∧ 1408 * 1408 < p ∧ p < 1408 * 1408 + 1408 :=
  ⟨1982467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ p : ℕ, p.Prime ∧ 1409 * 1409 < p ∧ p < 1409 * 1409 + 1409 :=
  ⟨1985287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ p : ℕ, p.Prime ∧ 1410 * 1410 < p ∧ p < 1410 * 1410 + 1410 :=
  ⟨1988101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ p : ℕ, p.Prime ∧ 1411 * 1411 < p ∧ p < 1411 * 1411 + 1411 :=
  ⟨1990927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ p : ℕ, p.Prime ∧ 1412 * 1412 < p ∧ p < 1412 * 1412 + 1412 :=
  ⟨1993757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ p : ℕ, p.Prime ∧ 1413 * 1413 < p ∧ p < 1413 * 1413 + 1413 :=
  ⟨1996573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ p : ℕ, p.Prime ∧ 1414 * 1414 < p ∧ p < 1414 * 1414 + 1414 :=
  ⟨1999423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ p : ℕ, p.Prime ∧ 1415 * 1415 < p ∧ p < 1415 * 1415 + 1415 :=
  ⟨2002229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ p : ℕ, p.Prime ∧ 1416 * 1416 < p ∧ p < 1416 * 1416 + 1416 :=
  ⟨2005057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ p : ℕ, p.Prime ∧ 1417 * 1417 < p ∧ p < 1417 * 1417 + 1417 :=
  ⟨2007899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ p : ℕ, p.Prime ∧ 1418 * 1418 < p ∧ p < 1418 * 1418 + 1418 :=
  ⟨2010727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ p : ℕ, p.Prime ∧ 1419 * 1419 < p ∧ p < 1419 * 1419 + 1419 :=
  ⟨2013589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ p : ℕ, p.Prime ∧ 1420 * 1420 < p ∧ p < 1420 * 1420 + 1420 :=
  ⟨2016401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ p : ℕ, p.Prime ∧ 1421 * 1421 < p ∧ p < 1421 * 1421 + 1421 :=
  ⟨2019257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ p : ℕ, p.Prime ∧ 1422 * 1422 < p ∧ p < 1422 * 1422 + 1422 :=
  ⟨2022101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ p : ℕ, p.Prime ∧ 1423 * 1423 < p ∧ p < 1423 * 1423 + 1423 :=
  ⟨2024933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ p : ℕ, p.Prime ∧ 1424 * 1424 < p ∧ p < 1424 * 1424 + 1424 :=
  ⟨2027783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ p : ℕ, p.Prime ∧ 1425 * 1425 < p ∧ p < 1425 * 1425 + 1425 :=
  ⟨2030627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ p : ℕ, p.Prime ∧ 1426 * 1426 < p ∧ p < 1426 * 1426 + 1426 :=
  ⟨2033497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ p : ℕ, p.Prime ∧ 1427 * 1427 < p ∧ p < 1427 * 1427 + 1427 :=
  ⟨2036339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ p : ℕ, p.Prime ∧ 1428 * 1428 < p ∧ p < 1428 * 1428 + 1428 :=
  ⟨2039197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ p : ℕ, p.Prime ∧ 1429 * 1429 < p ∧ p < 1429 * 1429 + 1429 :=
  ⟨2042059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ p : ℕ, p.Prime ∧ 1430 * 1430 < p ∧ p < 1430 * 1430 + 1430 :=
  ⟨2044901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ p : ℕ, p.Prime ∧ 1431 * 1431 < p ∧ p < 1431 * 1431 + 1431 :=
  ⟨2047781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ p : ℕ, p.Prime ∧ 1432 * 1432 < p ∧ p < 1432 * 1432 + 1432 :=
  ⟨2050639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ p : ℕ, p.Prime ∧ 1433 * 1433 < p ∧ p < 1433 * 1433 + 1433 :=
  ⟨2053507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ p : ℕ, p.Prime ∧ 1434 * 1434 < p ∧ p < 1434 * 1434 + 1434 :=
  ⟨2056357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ p : ℕ, p.Prime ∧ 1435 * 1435 < p ∧ p < 1435 * 1435 + 1435 :=
  ⟨2059231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ p : ℕ, p.Prime ∧ 1436 * 1436 < p ∧ p < 1436 * 1436 + 1436 :=
  ⟨2062129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ p : ℕ, p.Prime ∧ 1437 * 1437 < p ∧ p < 1437 * 1437 + 1437 :=
  ⟨2064971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ p : ℕ, p.Prime ∧ 1438 * 1438 < p ∧ p < 1438 * 1438 + 1438 :=
  ⟨2067851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ p : ℕ, p.Prime ∧ 1439 * 1439 < p ∧ p < 1439 * 1439 + 1439 :=
  ⟨2070737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ p : ℕ, p.Prime ∧ 1440 * 1440 < p ∧ p < 1440 * 1440 + 1440 :=
  ⟨2073601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ p : ℕ, p.Prime ∧ 1441 * 1441 < p ∧ p < 1441 * 1441 + 1441 :=
  ⟨2076539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ p : ℕ, p.Prime ∧ 1442 * 1442 < p ∧ p < 1442 * 1442 + 1442 :=
  ⟨2079401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ p : ℕ, p.Prime ∧ 1443 * 1443 < p ∧ p < 1443 * 1443 + 1443 :=
  ⟨2082253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ p : ℕ, p.Prime ∧ 1444 * 1444 < p ∧ p < 1444 * 1444 + 1444 :=
  ⟨2085143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ p : ℕ, p.Prime ∧ 1445 * 1445 < p ∧ p < 1445 * 1445 + 1445 :=
  ⟨2088061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ p : ℕ, p.Prime ∧ 1446 * 1446 < p ∧ p < 1446 * 1446 + 1446 :=
  ⟨2090923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ p : ℕ, p.Prime ∧ 1447 * 1447 < p ∧ p < 1447 * 1447 + 1447 :=
  ⟨2093813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ p : ℕ, p.Prime ∧ 1448 * 1448 < p ∧ p < 1448 * 1448 + 1448 :=
  ⟨2096713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ p : ℕ, p.Prime ∧ 1449 * 1449 < p ∧ p < 1449 * 1449 + 1449 :=
  ⟨2099611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ p : ℕ, p.Prime ∧ 1450 * 1450 < p ∧ p < 1450 * 1450 + 1450 :=
  ⟨2102519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 : ∃ p : ℕ, p.Prime ∧ 1451 * 1451 < p ∧ p < 1451 * 1451 + 1451 :=
  ⟨2105407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ p : ℕ, p.Prime ∧ 1452 * 1452 < p ∧ p < 1452 * 1452 + 1452 :=
  ⟨2108317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ p : ℕ, p.Prime ∧ 1453 * 1453 < p ∧ p < 1453 * 1453 + 1453 :=
  ⟨2111231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ p : ℕ, p.Prime ∧ 1454 * 1454 < p ∧ p < 1454 * 1454 + 1454 :=
  ⟨2114141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ p : ℕ, p.Prime ∧ 1455 * 1455 < p ∧ p < 1455 * 1455 + 1455 :=
  ⟨2117039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ p : ℕ, p.Prime ∧ 1456 * 1456 < p ∧ p < 1456 * 1456 + 1456 :=
  ⟨2119937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ p : ℕ, p.Prime ∧ 1457 * 1457 < p ∧ p < 1457 * 1457 + 1457 :=
  ⟨2122853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ p : ℕ, p.Prime ∧ 1458 * 1458 < p ∧ p < 1458 * 1458 + 1458 :=
  ⟨2125771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ p : ℕ, p.Prime ∧ 1459 * 1459 < p ∧ p < 1459 * 1459 + 1459 :=
  ⟨2128697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ p : ℕ, p.Prime ∧ 1460 * 1460 < p ∧ p < 1460 * 1460 + 1460 :=
  ⟨2131601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ p : ℕ, p.Prime ∧ 1461 * 1461 < p ∧ p < 1461 * 1461 + 1461 :=
  ⟨2134529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ p : ℕ, p.Prime ∧ 1462 * 1462 < p ∧ p < 1462 * 1462 + 1462 :=
  ⟨2137451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ p : ℕ, p.Prime ∧ 1463 * 1463 < p ∧ p < 1463 * 1463 + 1463 :=
  ⟨2140387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ p : ℕ, p.Prime ∧ 1464 * 1464 < p ∧ p < 1464 * 1464 + 1464 :=
  ⟨2143313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ p : ℕ, p.Prime ∧ 1465 * 1465 < p ∧ p < 1465 * 1465 + 1465 :=
  ⟨2146231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ p : ℕ, p.Prime ∧ 1466 * 1466 < p ∧ p < 1466 * 1466 + 1466 :=
  ⟨2149171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ p : ℕ, p.Prime ∧ 1467 * 1467 < p ∧ p < 1467 * 1467 + 1467 :=
  ⟨2152093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ p : ℕ, p.Prime ∧ 1468 * 1468 < p ∧ p < 1468 * 1468 + 1468 :=
  ⟨2155057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ p : ℕ, p.Prime ∧ 1469 * 1469 < p ∧ p < 1469 * 1469 + 1469 :=
  ⟨2157989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ p : ℕ, p.Prime ∧ 1470 * 1470 < p ∧ p < 1470 * 1470 + 1470 :=
  ⟨2160913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ p : ℕ, p.Prime ∧ 1471 * 1471 < p ∧ p < 1471 * 1471 + 1471 :=
  ⟨2163851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ p : ℕ, p.Prime ∧ 1472 * 1472 < p ∧ p < 1472 * 1472 + 1472 :=
  ⟨2166797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ p : ℕ, p.Prime ∧ 1473 * 1473 < p ∧ p < 1473 * 1473 + 1473 :=
  ⟨2169749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ p : ℕ, p.Prime ∧ 1474 * 1474 < p ∧ p < 1474 * 1474 + 1474 :=
  ⟨2172679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ p : ℕ, p.Prime ∧ 1475 * 1475 < p ∧ p < 1475 * 1475 + 1475 :=
  ⟨2175629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ p : ℕ, p.Prime ∧ 1476 * 1476 < p ∧ p < 1476 * 1476 + 1476 :=
  ⟨2178581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ p : ℕ, p.Prime ∧ 1477 * 1477 < p ∧ p < 1477 * 1477 + 1477 :=
  ⟨2181539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ p : ℕ, p.Prime ∧ 1478 * 1478 < p ∧ p < 1478 * 1478 + 1478 :=
  ⟨2184491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ p : ℕ, p.Prime ∧ 1479 * 1479 < p ∧ p < 1479 * 1479 + 1479 :=
  ⟨2187457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ p : ℕ, p.Prime ∧ 1480 * 1480 < p ∧ p < 1480 * 1480 + 1480 :=
  ⟨2190403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ p : ℕ, p.Prime ∧ 1481 * 1481 < p ∧ p < 1481 * 1481 + 1481 :=
  ⟨2193371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ p : ℕ, p.Prime ∧ 1482 * 1482 < p ∧ p < 1482 * 1482 + 1482 :=
  ⟨2196331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ p : ℕ, p.Prime ∧ 1483 * 1483 < p ∧ p < 1483 * 1483 + 1483 :=
  ⟨2199299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ p : ℕ, p.Prime ∧ 1484 * 1484 < p ∧ p < 1484 * 1484 + 1484 :=
  ⟨2202269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ p : ℕ, p.Prime ∧ 1485 * 1485 < p ∧ p < 1485 * 1485 + 1485 :=
  ⟨2205233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ p : ℕ, p.Prime ∧ 1486 * 1486 < p ∧ p < 1486 * 1486 + 1486 :=
  ⟨2208203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ p : ℕ, p.Prime ∧ 1487 * 1487 < p ∧ p < 1487 * 1487 + 1487 :=
  ⟨2211179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ p : ℕ, p.Prime ∧ 1488 * 1488 < p ∧ p < 1488 * 1488 + 1488 :=
  ⟨2214161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ p : ℕ, p.Prime ∧ 1489 * 1489 < p ∧ p < 1489 * 1489 + 1489 :=
  ⟨2217143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ p : ℕ, p.Prime ∧ 1490 * 1490 < p ∧ p < 1490 * 1490 + 1490 :=
  ⟨2220151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ p : ℕ, p.Prime ∧ 1491 * 1491 < p ∧ p < 1491 * 1491 + 1491 :=
  ⟨2223101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ p : ℕ, p.Prime ∧ 1492 * 1492 < p ∧ p < 1492 * 1492 + 1492 :=
  ⟨2226089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ p : ℕ, p.Prime ∧ 1493 * 1493 < p ∧ p < 1493 * 1493 + 1493 :=
  ⟨2229083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ p : ℕ, p.Prime ∧ 1494 * 1494 < p ∧ p < 1494 * 1494 + 1494 :=
  ⟨2232037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ p : ℕ, p.Prime ∧ 1495 * 1495 < p ∧ p < 1495 * 1495 + 1495 :=
  ⟨2235031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ p : ℕ, p.Prime ∧ 1496 * 1496 < p ∧ p < 1496 * 1496 + 1496 :=
  ⟨2238023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ p : ℕ, p.Prime ∧ 1497 * 1497 < p ∧ p < 1497 * 1497 + 1497 :=
  ⟨2241011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ p : ℕ, p.Prime ∧ 1498 * 1498 < p ∧ p < 1498 * 1498 + 1498 :=
  ⟨2244091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ p : ℕ, p.Prime ∧ 1499 * 1499 < p ∧ p < 1499 * 1499 + 1499 :=
  ⟨2247019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ p : ℕ, p.Prime ∧ 1500 * 1500 < p ∧ p < 1500 * 1500 + 1500 :=
  ⟨2250013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1351_1370 (m : ℕ) (hlo : 1351 ≤ m) (hhi : m ≤ 1370) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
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
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
private theorem exists_block_1371_1390 (m : ℕ) (hlo : 1371 ≤ m) (hhi : m ≤ 1390) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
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
  · exact exists_1385
  · exact exists_1386
  · exact exists_1387
  · exact exists_1388
  · exact exists_1389
  · exact exists_1390
private theorem exists_block_1391_1410 (m : ℕ) (hlo : 1391 ≤ m) (hhi : m ≤ 1410) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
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
  · exact exists_1405
  · exact exists_1406
  · exact exists_1407
  · exact exists_1408
  · exact exists_1409
  · exact exists_1410
private theorem exists_block_1411_1430 (m : ℕ) (hlo : 1411 ≤ m) (hhi : m ≤ 1430) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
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
  · exact exists_1425
  · exact exists_1426
  · exact exists_1427
  · exact exists_1428
  · exact exists_1429
  · exact exists_1430
private theorem exists_block_1431_1450 (m : ℕ) (hlo : 1431 ≤ m) (hhi : m ≤ 1450) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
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
  · exact exists_1445
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450
private theorem exists_block_1451_1470 (m : ℕ) (hlo : 1451 ≤ m) (hhi : m ≤ 1470) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_1451
  · exact exists_1452
  · exact exists_1453
  · exact exists_1454
  · exact exists_1455
  · exact exists_1456
  · exact exists_1457
  · exact exists_1458
  · exact exists_1459
  · exact exists_1460
  · exact exists_1461
  · exact exists_1462
  · exact exists_1463
  · exact exists_1464
  · exact exists_1465
  · exact exists_1466
  · exact exists_1467
  · exact exists_1468
  · exact exists_1469
  · exact exists_1470
private theorem exists_block_1471_1490 (m : ℕ) (hlo : 1471 ≤ m) (hhi : m ≤ 1490) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
  · exact exists_1476
  · exact exists_1477
  · exact exists_1478
  · exact exists_1479
  · exact exists_1480
  · exact exists_1481
  · exact exists_1482
  · exact exists_1483
  · exact exists_1484
  · exact exists_1485
  · exact exists_1486
  · exact exists_1487
  · exact exists_1488
  · exact exists_1489
  · exact exists_1490
private theorem exists_block_1491_1500 (m : ℕ) (hlo : 1491 ≤ m) (hhi : m ≤ 1500) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_1491
  · exact exists_1492
  · exact exists_1493
  · exact exists_1494
  · exact exists_1495
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500

private theorem exists_of_range (m : ℕ) (hn : 1350 < m) (hN : m ≤ 1500) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  rcases Nat.lt_or_ge m 1371 with h1371 | h1371
  · exact exists_block_1351_1370 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1371)
  rcases Nat.lt_or_ge m 1391 with h1391 | h1391
  · exact exists_block_1371_1390 m h1371 (Nat.lt_succ_iff.mp h1391)
  rcases Nat.lt_or_ge m 1411 with h1411 | h1411
  · exact exists_block_1391_1410 m h1391 (Nat.lt_succ_iff.mp h1411)
  rcases Nat.lt_or_ge m 1431 with h1431 | h1431
  · exact exists_block_1411_1430 m h1411 (Nat.lt_succ_iff.mp h1431)
  rcases Nat.lt_or_ge m 1451 with h1451 | h1451
  · exact exists_block_1431_1450 m h1431 (Nat.lt_succ_iff.mp h1451)
  rcases Nat.lt_or_ge m 1471 with h1471 | h1471
  · exact exists_block_1451_1470 m h1451 (Nat.lt_succ_iff.mp h1471)
  rcases Nat.lt_or_ge m 1491 with h1491 | h1491
  · exact exists_block_1471_1490 m h1471 (Nat.lt_succ_iff.mp h1491)
  exact exists_block_1491_1500 m h1491 hN

def H1 : Prop :=
  ∀ m : ℕ, 1350 < m → m ≤ 1500 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

def H2 : Prop :=
  ∀ m : ℕ, 1500 < m → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a002620_R2_H1_R1_H2_R1.H4 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 1500 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a002620_R2_H1_R1_H2_R1_H4_R1
