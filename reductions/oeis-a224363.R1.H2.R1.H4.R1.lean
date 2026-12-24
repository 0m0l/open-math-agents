import OMAReductions.R_oeis_a224363_R1_H2_R1
import Mathlib

/-
  Every n with 1401 ≤ n ≤ 1550: there is a prime p with n^2 < p < (n + 1)^2.
  The leftover is every n > 1550.
-/

namespace OMA.R_oeis_a224363_R1_H2_R1_H4_R1

private theorem exists_1401 : ∃ p : ℕ, p.Prime ∧ 1401 ^ 2 < p ∧ p < (1401 + 1) ^ 2 :=
  ⟨1962809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ p : ℕ, p.Prime ∧ 1402 ^ 2 < p ∧ p < (1402 + 1) ^ 2 :=
  ⟨1965619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ p : ℕ, p.Prime ∧ 1403 ^ 2 < p ∧ p < (1403 + 1) ^ 2 :=
  ⟨1968427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ p : ℕ, p.Prime ∧ 1404 ^ 2 < p ∧ p < (1404 + 1) ^ 2 :=
  ⟨1971241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ p : ℕ, p.Prime ∧ 1405 ^ 2 < p ∧ p < (1405 + 1) ^ 2 :=
  ⟨1974029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ p : ℕ, p.Prime ∧ 1406 ^ 2 < p ∧ p < (1406 + 1) ^ 2 :=
  ⟨1976837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ p : ℕ, p.Prime ∧ 1407 ^ 2 < p ∧ p < (1407 + 1) ^ 2 :=
  ⟨1979683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ p : ℕ, p.Prime ∧ 1408 ^ 2 < p ∧ p < (1408 + 1) ^ 2 :=
  ⟨1982467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ p : ℕ, p.Prime ∧ 1409 ^ 2 < p ∧ p < (1409 + 1) ^ 2 :=
  ⟨1985287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ p : ℕ, p.Prime ∧ 1410 ^ 2 < p ∧ p < (1410 + 1) ^ 2 :=
  ⟨1988101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ p : ℕ, p.Prime ∧ 1411 ^ 2 < p ∧ p < (1411 + 1) ^ 2 :=
  ⟨1990927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ p : ℕ, p.Prime ∧ 1412 ^ 2 < p ∧ p < (1412 + 1) ^ 2 :=
  ⟨1993757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ p : ℕ, p.Prime ∧ 1413 ^ 2 < p ∧ p < (1413 + 1) ^ 2 :=
  ⟨1996573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ p : ℕ, p.Prime ∧ 1414 ^ 2 < p ∧ p < (1414 + 1) ^ 2 :=
  ⟨1999423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ p : ℕ, p.Prime ∧ 1415 ^ 2 < p ∧ p < (1415 + 1) ^ 2 :=
  ⟨2002229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ p : ℕ, p.Prime ∧ 1416 ^ 2 < p ∧ p < (1416 + 1) ^ 2 :=
  ⟨2005057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ p : ℕ, p.Prime ∧ 1417 ^ 2 < p ∧ p < (1417 + 1) ^ 2 :=
  ⟨2007899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ p : ℕ, p.Prime ∧ 1418 ^ 2 < p ∧ p < (1418 + 1) ^ 2 :=
  ⟨2010727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ p : ℕ, p.Prime ∧ 1419 ^ 2 < p ∧ p < (1419 + 1) ^ 2 :=
  ⟨2013589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ p : ℕ, p.Prime ∧ 1420 ^ 2 < p ∧ p < (1420 + 1) ^ 2 :=
  ⟨2016401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ p : ℕ, p.Prime ∧ 1421 ^ 2 < p ∧ p < (1421 + 1) ^ 2 :=
  ⟨2019257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ p : ℕ, p.Prime ∧ 1422 ^ 2 < p ∧ p < (1422 + 1) ^ 2 :=
  ⟨2022101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ p : ℕ, p.Prime ∧ 1423 ^ 2 < p ∧ p < (1423 + 1) ^ 2 :=
  ⟨2024933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ p : ℕ, p.Prime ∧ 1424 ^ 2 < p ∧ p < (1424 + 1) ^ 2 :=
  ⟨2027783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ p : ℕ, p.Prime ∧ 1425 ^ 2 < p ∧ p < (1425 + 1) ^ 2 :=
  ⟨2030627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ p : ℕ, p.Prime ∧ 1426 ^ 2 < p ∧ p < (1426 + 1) ^ 2 :=
  ⟨2033497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ p : ℕ, p.Prime ∧ 1427 ^ 2 < p ∧ p < (1427 + 1) ^ 2 :=
  ⟨2036339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ p : ℕ, p.Prime ∧ 1428 ^ 2 < p ∧ p < (1428 + 1) ^ 2 :=
  ⟨2039197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ p : ℕ, p.Prime ∧ 1429 ^ 2 < p ∧ p < (1429 + 1) ^ 2 :=
  ⟨2042059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ p : ℕ, p.Prime ∧ 1430 ^ 2 < p ∧ p < (1430 + 1) ^ 2 :=
  ⟨2044901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ p : ℕ, p.Prime ∧ 1431 ^ 2 < p ∧ p < (1431 + 1) ^ 2 :=
  ⟨2047781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ p : ℕ, p.Prime ∧ 1432 ^ 2 < p ∧ p < (1432 + 1) ^ 2 :=
  ⟨2050639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ p : ℕ, p.Prime ∧ 1433 ^ 2 < p ∧ p < (1433 + 1) ^ 2 :=
  ⟨2053507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ p : ℕ, p.Prime ∧ 1434 ^ 2 < p ∧ p < (1434 + 1) ^ 2 :=
  ⟨2056357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ p : ℕ, p.Prime ∧ 1435 ^ 2 < p ∧ p < (1435 + 1) ^ 2 :=
  ⟨2059231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ p : ℕ, p.Prime ∧ 1436 ^ 2 < p ∧ p < (1436 + 1) ^ 2 :=
  ⟨2062129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ p : ℕ, p.Prime ∧ 1437 ^ 2 < p ∧ p < (1437 + 1) ^ 2 :=
  ⟨2064971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ p : ℕ, p.Prime ∧ 1438 ^ 2 < p ∧ p < (1438 + 1) ^ 2 :=
  ⟨2067851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ p : ℕ, p.Prime ∧ 1439 ^ 2 < p ∧ p < (1439 + 1) ^ 2 :=
  ⟨2070737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ p : ℕ, p.Prime ∧ 1440 ^ 2 < p ∧ p < (1440 + 1) ^ 2 :=
  ⟨2073601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ p : ℕ, p.Prime ∧ 1441 ^ 2 < p ∧ p < (1441 + 1) ^ 2 :=
  ⟨2076539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ p : ℕ, p.Prime ∧ 1442 ^ 2 < p ∧ p < (1442 + 1) ^ 2 :=
  ⟨2079401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ p : ℕ, p.Prime ∧ 1443 ^ 2 < p ∧ p < (1443 + 1) ^ 2 :=
  ⟨2082253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ p : ℕ, p.Prime ∧ 1444 ^ 2 < p ∧ p < (1444 + 1) ^ 2 :=
  ⟨2085143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ p : ℕ, p.Prime ∧ 1445 ^ 2 < p ∧ p < (1445 + 1) ^ 2 :=
  ⟨2088061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ p : ℕ, p.Prime ∧ 1446 ^ 2 < p ∧ p < (1446 + 1) ^ 2 :=
  ⟨2090923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ p : ℕ, p.Prime ∧ 1447 ^ 2 < p ∧ p < (1447 + 1) ^ 2 :=
  ⟨2093813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ p : ℕ, p.Prime ∧ 1448 ^ 2 < p ∧ p < (1448 + 1) ^ 2 :=
  ⟨2096713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ p : ℕ, p.Prime ∧ 1449 ^ 2 < p ∧ p < (1449 + 1) ^ 2 :=
  ⟨2099611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ p : ℕ, p.Prime ∧ 1450 ^ 2 < p ∧ p < (1450 + 1) ^ 2 :=
  ⟨2102519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 : ∃ p : ℕ, p.Prime ∧ 1451 ^ 2 < p ∧ p < (1451 + 1) ^ 2 :=
  ⟨2105407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ p : ℕ, p.Prime ∧ 1452 ^ 2 < p ∧ p < (1452 + 1) ^ 2 :=
  ⟨2108317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ p : ℕ, p.Prime ∧ 1453 ^ 2 < p ∧ p < (1453 + 1) ^ 2 :=
  ⟨2111231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ p : ℕ, p.Prime ∧ 1454 ^ 2 < p ∧ p < (1454 + 1) ^ 2 :=
  ⟨2114141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ p : ℕ, p.Prime ∧ 1455 ^ 2 < p ∧ p < (1455 + 1) ^ 2 :=
  ⟨2117039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ p : ℕ, p.Prime ∧ 1456 ^ 2 < p ∧ p < (1456 + 1) ^ 2 :=
  ⟨2119937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ p : ℕ, p.Prime ∧ 1457 ^ 2 < p ∧ p < (1457 + 1) ^ 2 :=
  ⟨2122853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ p : ℕ, p.Prime ∧ 1458 ^ 2 < p ∧ p < (1458 + 1) ^ 2 :=
  ⟨2125771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ p : ℕ, p.Prime ∧ 1459 ^ 2 < p ∧ p < (1459 + 1) ^ 2 :=
  ⟨2128697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ p : ℕ, p.Prime ∧ 1460 ^ 2 < p ∧ p < (1460 + 1) ^ 2 :=
  ⟨2131601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ p : ℕ, p.Prime ∧ 1461 ^ 2 < p ∧ p < (1461 + 1) ^ 2 :=
  ⟨2134529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ p : ℕ, p.Prime ∧ 1462 ^ 2 < p ∧ p < (1462 + 1) ^ 2 :=
  ⟨2137451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ p : ℕ, p.Prime ∧ 1463 ^ 2 < p ∧ p < (1463 + 1) ^ 2 :=
  ⟨2140387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ p : ℕ, p.Prime ∧ 1464 ^ 2 < p ∧ p < (1464 + 1) ^ 2 :=
  ⟨2143313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ p : ℕ, p.Prime ∧ 1465 ^ 2 < p ∧ p < (1465 + 1) ^ 2 :=
  ⟨2146231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ p : ℕ, p.Prime ∧ 1466 ^ 2 < p ∧ p < (1466 + 1) ^ 2 :=
  ⟨2149171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ p : ℕ, p.Prime ∧ 1467 ^ 2 < p ∧ p < (1467 + 1) ^ 2 :=
  ⟨2152093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ p : ℕ, p.Prime ∧ 1468 ^ 2 < p ∧ p < (1468 + 1) ^ 2 :=
  ⟨2155057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ p : ℕ, p.Prime ∧ 1469 ^ 2 < p ∧ p < (1469 + 1) ^ 2 :=
  ⟨2157989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ p : ℕ, p.Prime ∧ 1470 ^ 2 < p ∧ p < (1470 + 1) ^ 2 :=
  ⟨2160913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ p : ℕ, p.Prime ∧ 1471 ^ 2 < p ∧ p < (1471 + 1) ^ 2 :=
  ⟨2163851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ p : ℕ, p.Prime ∧ 1472 ^ 2 < p ∧ p < (1472 + 1) ^ 2 :=
  ⟨2166797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ p : ℕ, p.Prime ∧ 1473 ^ 2 < p ∧ p < (1473 + 1) ^ 2 :=
  ⟨2169749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ p : ℕ, p.Prime ∧ 1474 ^ 2 < p ∧ p < (1474 + 1) ^ 2 :=
  ⟨2172679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ p : ℕ, p.Prime ∧ 1475 ^ 2 < p ∧ p < (1475 + 1) ^ 2 :=
  ⟨2175629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ p : ℕ, p.Prime ∧ 1476 ^ 2 < p ∧ p < (1476 + 1) ^ 2 :=
  ⟨2178581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ p : ℕ, p.Prime ∧ 1477 ^ 2 < p ∧ p < (1477 + 1) ^ 2 :=
  ⟨2181539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ p : ℕ, p.Prime ∧ 1478 ^ 2 < p ∧ p < (1478 + 1) ^ 2 :=
  ⟨2184491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ p : ℕ, p.Prime ∧ 1479 ^ 2 < p ∧ p < (1479 + 1) ^ 2 :=
  ⟨2187457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ p : ℕ, p.Prime ∧ 1480 ^ 2 < p ∧ p < (1480 + 1) ^ 2 :=
  ⟨2190403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ p : ℕ, p.Prime ∧ 1481 ^ 2 < p ∧ p < (1481 + 1) ^ 2 :=
  ⟨2193371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ p : ℕ, p.Prime ∧ 1482 ^ 2 < p ∧ p < (1482 + 1) ^ 2 :=
  ⟨2196331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ p : ℕ, p.Prime ∧ 1483 ^ 2 < p ∧ p < (1483 + 1) ^ 2 :=
  ⟨2199299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ p : ℕ, p.Prime ∧ 1484 ^ 2 < p ∧ p < (1484 + 1) ^ 2 :=
  ⟨2202269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ p : ℕ, p.Prime ∧ 1485 ^ 2 < p ∧ p < (1485 + 1) ^ 2 :=
  ⟨2205233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ p : ℕ, p.Prime ∧ 1486 ^ 2 < p ∧ p < (1486 + 1) ^ 2 :=
  ⟨2208203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ p : ℕ, p.Prime ∧ 1487 ^ 2 < p ∧ p < (1487 + 1) ^ 2 :=
  ⟨2211179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ p : ℕ, p.Prime ∧ 1488 ^ 2 < p ∧ p < (1488 + 1) ^ 2 :=
  ⟨2214161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ p : ℕ, p.Prime ∧ 1489 ^ 2 < p ∧ p < (1489 + 1) ^ 2 :=
  ⟨2217143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ p : ℕ, p.Prime ∧ 1490 ^ 2 < p ∧ p < (1490 + 1) ^ 2 :=
  ⟨2220151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ p : ℕ, p.Prime ∧ 1491 ^ 2 < p ∧ p < (1491 + 1) ^ 2 :=
  ⟨2223101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ p : ℕ, p.Prime ∧ 1492 ^ 2 < p ∧ p < (1492 + 1) ^ 2 :=
  ⟨2226089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ p : ℕ, p.Prime ∧ 1493 ^ 2 < p ∧ p < (1493 + 1) ^ 2 :=
  ⟨2229083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ p : ℕ, p.Prime ∧ 1494 ^ 2 < p ∧ p < (1494 + 1) ^ 2 :=
  ⟨2232037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ p : ℕ, p.Prime ∧ 1495 ^ 2 < p ∧ p < (1495 + 1) ^ 2 :=
  ⟨2235031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ p : ℕ, p.Prime ∧ 1496 ^ 2 < p ∧ p < (1496 + 1) ^ 2 :=
  ⟨2238023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ p : ℕ, p.Prime ∧ 1497 ^ 2 < p ∧ p < (1497 + 1) ^ 2 :=
  ⟨2241011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ p : ℕ, p.Prime ∧ 1498 ^ 2 < p ∧ p < (1498 + 1) ^ 2 :=
  ⟨2244091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ p : ℕ, p.Prime ∧ 1499 ^ 2 < p ∧ p < (1499 + 1) ^ 2 :=
  ⟨2247019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ p : ℕ, p.Prime ∧ 1500 ^ 2 < p ∧ p < (1500 + 1) ^ 2 :=
  ⟨2250013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ p : ℕ, p.Prime ∧ 1501 ^ 2 < p ∧ p < (1501 + 1) ^ 2 :=
  ⟨2253023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ p : ℕ, p.Prime ∧ 1502 ^ 2 < p ∧ p < (1502 + 1) ^ 2 :=
  ⟨2256013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ p : ℕ, p.Prime ∧ 1503 ^ 2 < p ∧ p < (1503 + 1) ^ 2 :=
  ⟨2259029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ p : ℕ, p.Prime ∧ 1504 ^ 2 < p ∧ p < (1504 + 1) ^ 2 :=
  ⟨2262017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ p : ℕ, p.Prime ∧ 1505 ^ 2 < p ∧ p < (1505 + 1) ^ 2 :=
  ⟨2265049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ p : ℕ, p.Prime ∧ 1506 ^ 2 < p ∧ p < (1506 + 1) ^ 2 :=
  ⟨2268043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ p : ℕ, p.Prime ∧ 1507 ^ 2 < p ∧ p < (1507 + 1) ^ 2 :=
  ⟨2271053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ p : ℕ, p.Prime ∧ 1508 ^ 2 < p ∧ p < (1508 + 1) ^ 2 :=
  ⟨2274089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ p : ℕ, p.Prime ∧ 1509 ^ 2 < p ∧ p < (1509 + 1) ^ 2 :=
  ⟨2277083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ p : ℕ, p.Prime ∧ 1510 ^ 2 < p ∧ p < (1510 + 1) ^ 2 :=
  ⟨2280107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ p : ℕ, p.Prime ∧ 1511 ^ 2 < p ∧ p < (1511 + 1) ^ 2 :=
  ⟨2283137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ p : ℕ, p.Prime ∧ 1512 ^ 2 < p ∧ p < (1512 + 1) ^ 2 :=
  ⟨2286149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ p : ℕ, p.Prime ∧ 1513 ^ 2 < p ∧ p < (1513 + 1) ^ 2 :=
  ⟨2289179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ p : ℕ, p.Prime ∧ 1514 ^ 2 < p ∧ p < (1514 + 1) ^ 2 :=
  ⟨2292221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ p : ℕ, p.Prime ∧ 1515 ^ 2 < p ∧ p < (1515 + 1) ^ 2 :=
  ⟨2295233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ p : ℕ, p.Prime ∧ 1516 ^ 2 < p ∧ p < (1516 + 1) ^ 2 :=
  ⟨2298293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ p : ℕ, p.Prime ∧ 1517 ^ 2 < p ∧ p < (1517 + 1) ^ 2 :=
  ⟨2301293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ p : ℕ, p.Prime ∧ 1518 ^ 2 < p ∧ p < (1518 + 1) ^ 2 :=
  ⟨2304343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ p : ℕ, p.Prime ∧ 1519 ^ 2 < p ∧ p < (1519 + 1) ^ 2 :=
  ⟨2307367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ p : ℕ, p.Prime ∧ 1520 ^ 2 < p ∧ p < (1520 + 1) ^ 2 :=
  ⟨2310421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ p : ℕ, p.Prime ∧ 1521 ^ 2 < p ∧ p < (1521 + 1) ^ 2 :=
  ⟨2313461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ p : ℕ, p.Prime ∧ 1522 ^ 2 < p ∧ p < (1522 + 1) ^ 2 :=
  ⟨2316487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ p : ℕ, p.Prime ∧ 1523 ^ 2 < p ∧ p < (1523 + 1) ^ 2 :=
  ⟨2319533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ p : ℕ, p.Prime ∧ 1524 ^ 2 < p ∧ p < (1524 + 1) ^ 2 :=
  ⟨2322577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ p : ℕ, p.Prime ∧ 1525 ^ 2 < p ∧ p < (1525 + 1) ^ 2 :=
  ⟨2325629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ p : ℕ, p.Prime ∧ 1526 ^ 2 < p ∧ p < (1526 + 1) ^ 2 :=
  ⟨2328691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ p : ℕ, p.Prime ∧ 1527 ^ 2 < p ∧ p < (1527 + 1) ^ 2 :=
  ⟨2331733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ p : ℕ, p.Prime ∧ 1528 ^ 2 < p ∧ p < (1528 + 1) ^ 2 :=
  ⟨2334793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ p : ℕ, p.Prime ∧ 1529 ^ 2 < p ∧ p < (1529 + 1) ^ 2 :=
  ⟨2337851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ p : ℕ, p.Prime ∧ 1530 ^ 2 < p ∧ p < (1530 + 1) ^ 2 :=
  ⟨2340911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ p : ℕ, p.Prime ∧ 1531 ^ 2 < p ∧ p < (1531 + 1) ^ 2 :=
  ⟨2343967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ p : ℕ, p.Prime ∧ 1532 ^ 2 < p ∧ p < (1532 + 1) ^ 2 :=
  ⟨2347031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ p : ℕ, p.Prime ∧ 1533 ^ 2 < p ∧ p < (1533 + 1) ^ 2 :=
  ⟨2350093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ p : ℕ, p.Prime ∧ 1534 ^ 2 < p ∧ p < (1534 + 1) ^ 2 :=
  ⟨2353159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ p : ℕ, p.Prime ∧ 1535 ^ 2 < p ∧ p < (1535 + 1) ^ 2 :=
  ⟨2356259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ p : ℕ, p.Prime ∧ 1536 ^ 2 < p ∧ p < (1536 + 1) ^ 2 :=
  ⟨2359303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ p : ℕ, p.Prime ∧ 1537 ^ 2 < p ∧ p < (1537 + 1) ^ 2 :=
  ⟨2362411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ p : ℕ, p.Prime ∧ 1538 ^ 2 < p ∧ p < (1538 + 1) ^ 2 :=
  ⟨2365457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ p : ℕ, p.Prime ∧ 1539 ^ 2 < p ∧ p < (1539 + 1) ^ 2 :=
  ⟨2368523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ p : ℕ, p.Prime ∧ 1540 ^ 2 < p ∧ p < (1540 + 1) ^ 2 :=
  ⟨2371609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ p : ℕ, p.Prime ∧ 1541 ^ 2 < p ∧ p < (1541 + 1) ^ 2 :=
  ⟨2374699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ p : ℕ, p.Prime ∧ 1542 ^ 2 < p ∧ p < (1542 + 1) ^ 2 :=
  ⟨2377769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ p : ℕ, p.Prime ∧ 1543 ^ 2 < p ∧ p < (1543 + 1) ^ 2 :=
  ⟨2380853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ p : ℕ, p.Prime ∧ 1544 ^ 2 < p ∧ p < (1544 + 1) ^ 2 :=
  ⟨2383943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ p : ℕ, p.Prime ∧ 1545 ^ 2 < p ∧ p < (1545 + 1) ^ 2 :=
  ⟨2387039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ p : ℕ, p.Prime ∧ 1546 ^ 2 < p ∧ p < (1546 + 1) ^ 2 :=
  ⟨2390117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ p : ℕ, p.Prime ∧ 1547 ^ 2 < p ∧ p < (1547 + 1) ^ 2 :=
  ⟨2393233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ p : ℕ, p.Prime ∧ 1548 ^ 2 < p ∧ p < (1548 + 1) ^ 2 :=
  ⟨2396309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ p : ℕ, p.Prime ∧ 1549 ^ 2 < p ∧ p < (1549 + 1) ^ 2 :=
  ⟨2399407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ p : ℕ, p.Prime ∧ 1550 ^ 2 < p ∧ p < (1550 + 1) ^ 2 :=
  ⟨2402501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1401_1420 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1420) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
private theorem exists_block_1441_1460 (n : ℕ) (hlo : 1441 ≤ n) (hhi : n ≤ 1460) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
private theorem exists_block_1461_1480 (n : ℕ) (hlo : 1461 ≤ n) (hhi : n ≤ 1480) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
private theorem exists_block_1481_1500 (n : ℕ) (hlo : 1481 ≤ n) (hhi : n ≤ 1500) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
private theorem exists_block_1501_1520 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1520) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520
private theorem exists_block_1521_1540 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1540) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
private theorem exists_block_1541_1550 (n : ℕ) (hlo : 1541 ≤ n) (hhi : n ≤ 1550) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550

private theorem exists_of_range (n : ℕ) (hn : 1400 < n) (hN : n ≤ 1550) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  rcases Nat.lt_or_ge n 1421 with h1421 | h1421
  · exact exists_block_1401_1420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1421)
  rcases Nat.lt_or_ge n 1441 with h1441 | h1441
  · exact exists_block_1421_1440 n h1421 (Nat.lt_succ_iff.mp h1441)
  rcases Nat.lt_or_ge n 1461 with h1461 | h1461
  · exact exists_block_1441_1460 n h1441 (Nat.lt_succ_iff.mp h1461)
  rcases Nat.lt_or_ge n 1481 with h1481 | h1481
  · exact exists_block_1461_1480 n h1461 (Nat.lt_succ_iff.mp h1481)
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact exists_block_1481_1500 n h1481 (Nat.lt_succ_iff.mp h1501)
  rcases Nat.lt_or_ge n 1521 with h1521 | h1521
  · exact exists_block_1501_1520 n h1501 (Nat.lt_succ_iff.mp h1521)
  rcases Nat.lt_or_ge n 1541 with h1541 | h1541
  · exact exists_block_1521_1540 n h1521 (Nat.lt_succ_iff.mp h1541)
  exact exists_block_1541_1550 n h1541 hN

def H1 : Prop :=
  ∀ n : ℕ, 1400 < n → n ≤ 1550 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1550 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a224363_R1_H2_R1.H4 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1550 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a224363_R1_H2_R1_H4_R1
