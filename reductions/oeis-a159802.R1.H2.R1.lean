import OMAReductions.R_oeis_a159802_R1
import Mathlib

/-
  Every m with 500 < m ≤ 650 has a prime p with 4m^2 + 1 ≤ p < (2m+1)^2 - 2m.
  The leftover is every m > 650.
-/

namespace OMA.R_oeis_a159802_R1_H2_R1

private theorem exists_501 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 501 ^ 2 + 1 ≤ p ∧ p < (2 * 501 + 1) ^ 2 - 2 * 501 :=
  ⟨1004027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 502 ^ 2 + 1 ≤ p ∧ p < (2 * 502 + 1) ^ 2 - 2 * 502 :=
  ⟨1008017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 503 ^ 2 + 1 ≤ p ∧ p < (2 * 503 + 1) ^ 2 - 2 * 503 :=
  ⟨1012043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 504 ^ 2 + 1 ≤ p ∧ p < (2 * 504 + 1) ^ 2 - 2 * 504 :=
  ⟨1016069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 505 ^ 2 + 1 ≤ p ∧ p < (2 * 505 + 1) ^ 2 - 2 * 505 :=
  ⟨1020101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 506 ^ 2 + 1 ≤ p ∧ p < (2 * 506 + 1) ^ 2 - 2 * 506 :=
  ⟨1024151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 507 ^ 2 + 1 ≤ p ∧ p < (2 * 507 + 1) ^ 2 - 2 * 507 :=
  ⟨1028201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 508 ^ 2 + 1 ≤ p ∧ p < (2 * 508 + 1) ^ 2 - 2 * 508 :=
  ⟨1032259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 509 ^ 2 + 1 ≤ p ∧ p < (2 * 509 + 1) ^ 2 - 2 * 509 :=
  ⟨1036327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 510 ^ 2 + 1 ≤ p ∧ p < (2 * 510 + 1) ^ 2 - 2 * 510 :=
  ⟨1040407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 511 ^ 2 + 1 ≤ p ∧ p < (2 * 511 + 1) ^ 2 - 2 * 511 :=
  ⟨1044509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 512 ^ 2 + 1 ≤ p ∧ p < (2 * 512 + 1) ^ 2 - 2 * 512 :=
  ⟨1048583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 513 ^ 2 + 1 ≤ p ∧ p < (2 * 513 + 1) ^ 2 - 2 * 513 :=
  ⟨1052693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 514 ^ 2 + 1 ≤ p ∧ p < (2 * 514 + 1) ^ 2 - 2 * 514 :=
  ⟨1056793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 515 ^ 2 + 1 ≤ p ∧ p < (2 * 515 + 1) ^ 2 - 2 * 515 :=
  ⟨1060937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 516 ^ 2 + 1 ≤ p ∧ p < (2 * 516 + 1) ^ 2 - 2 * 516 :=
  ⟨1065037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 517 ^ 2 + 1 ≤ p ∧ p < (2 * 517 + 1) ^ 2 - 2 * 517 :=
  ⟨1069171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 518 ^ 2 + 1 ≤ p ∧ p < (2 * 518 + 1) ^ 2 - 2 * 518 :=
  ⟨1073297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 519 ^ 2 + 1 ≤ p ∧ p < (2 * 519 + 1) ^ 2 - 2 * 519 :=
  ⟨1077449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 520 ^ 2 + 1 ≤ p ∧ p < (2 * 520 + 1) ^ 2 - 2 * 520 :=
  ⟨1081631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 521 ^ 2 + 1 ≤ p ∧ p < (2 * 521 + 1) ^ 2 - 2 * 521 :=
  ⟨1085767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 522 ^ 2 + 1 ≤ p ∧ p < (2 * 522 + 1) ^ 2 - 2 * 522 :=
  ⟨1089941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 523 ^ 2 + 1 ≤ p ∧ p < (2 * 523 + 1) ^ 2 - 2 * 523 :=
  ⟨1094123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 524 ^ 2 + 1 ≤ p ∧ p < (2 * 524 + 1) ^ 2 - 2 * 524 :=
  ⟨1098311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 525 ^ 2 + 1 ≤ p ∧ p < (2 * 525 + 1) ^ 2 - 2 * 525 :=
  ⟨1102523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 526 ^ 2 + 1 ≤ p ∧ p < (2 * 526 + 1) ^ 2 - 2 * 526 :=
  ⟨1106741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 527 ^ 2 + 1 ≤ p ∧ p < (2 * 527 + 1) ^ 2 - 2 * 527 :=
  ⟨1110917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 528 ^ 2 + 1 ≤ p ∧ p < (2 * 528 + 1) ^ 2 - 2 * 528 :=
  ⟨1115189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 529 ^ 2 + 1 ≤ p ∧ p < (2 * 529 + 1) ^ 2 - 2 * 529 :=
  ⟨1119389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 530 ^ 2 + 1 ≤ p ∧ p < (2 * 530 + 1) ^ 2 - 2 * 530 :=
  ⟨1123601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 531 ^ 2 + 1 ≤ p ∧ p < (2 * 531 + 1) ^ 2 - 2 * 531 :=
  ⟨1127849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 532 ^ 2 + 1 ≤ p ∧ p < (2 * 532 + 1) ^ 2 - 2 * 532 :=
  ⟨1132123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 533 ^ 2 + 1 ≤ p ∧ p < (2 * 533 + 1) ^ 2 - 2 * 533 :=
  ⟨1136357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 534 ^ 2 + 1 ≤ p ∧ p < (2 * 534 + 1) ^ 2 - 2 * 534 :=
  ⟨1140637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 535 ^ 2 + 1 ≤ p ∧ p < (2 * 535 + 1) ^ 2 - 2 * 535 :=
  ⟨1144901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 536 ^ 2 + 1 ≤ p ∧ p < (2 * 536 + 1) ^ 2 - 2 * 536 :=
  ⟨1149191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 537 ^ 2 + 1 ≤ p ∧ p < (2 * 537 + 1) ^ 2 - 2 * 537 :=
  ⟨1153483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 538 ^ 2 + 1 ≤ p ∧ p < (2 * 538 + 1) ^ 2 - 2 * 538 :=
  ⟨1157791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 539 ^ 2 + 1 ≤ p ∧ p < (2 * 539 + 1) ^ 2 - 2 * 539 :=
  ⟨1162093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 540 ^ 2 + 1 ≤ p ∧ p < (2 * 540 + 1) ^ 2 - 2 * 540 :=
  ⟨1166401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 541 ^ 2 + 1 ≤ p ∧ p < (2 * 541 + 1) ^ 2 - 2 * 541 :=
  ⟨1170727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 542 ^ 2 + 1 ≤ p ∧ p < (2 * 542 + 1) ^ 2 - 2 * 542 :=
  ⟨1175071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 543 ^ 2 + 1 ≤ p ∧ p < (2 * 543 + 1) ^ 2 - 2 * 543 :=
  ⟨1179403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 544 ^ 2 + 1 ≤ p ∧ p < (2 * 544 + 1) ^ 2 - 2 * 544 :=
  ⟨1183753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 545 ^ 2 + 1 ≤ p ∧ p < (2 * 545 + 1) ^ 2 - 2 * 545 :=
  ⟨1188149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 546 ^ 2 + 1 ≤ p ∧ p < (2 * 546 + 1) ^ 2 - 2 * 546 :=
  ⟨1192469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 547 ^ 2 + 1 ≤ p ∧ p < (2 * 547 + 1) ^ 2 - 2 * 547 :=
  ⟨1196837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 548 ^ 2 + 1 ≤ p ∧ p < (2 * 548 + 1) ^ 2 - 2 * 548 :=
  ⟨1201217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 549 ^ 2 + 1 ≤ p ∧ p < (2 * 549 + 1) ^ 2 - 2 * 549 :=
  ⟨1205609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 550 ^ 2 + 1 ≤ p ∧ p < (2 * 550 + 1) ^ 2 - 2 * 550 :=
  ⟨1210003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 551 ^ 2 + 1 ≤ p ∧ p < (2 * 551 + 1) ^ 2 - 2 * 551 :=
  ⟨1214407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 552 ^ 2 + 1 ≤ p ∧ p < (2 * 552 + 1) ^ 2 - 2 * 552 :=
  ⟨1218821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 553 ^ 2 + 1 ≤ p ∧ p < (2 * 553 + 1) ^ 2 - 2 * 553 :=
  ⟨1223237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 554 ^ 2 + 1 ≤ p ∧ p < (2 * 554 + 1) ^ 2 - 2 * 554 :=
  ⟨1227683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 555 ^ 2 + 1 ≤ p ∧ p < (2 * 555 + 1) ^ 2 - 2 * 555 :=
  ⟨1232171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 556 ^ 2 + 1 ≤ p ∧ p < (2 * 556 + 1) ^ 2 - 2 * 556 :=
  ⟨1236553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 557 ^ 2 + 1 ≤ p ∧ p < (2 * 557 + 1) ^ 2 - 2 * 557 :=
  ⟨1240999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 558 ^ 2 + 1 ≤ p ∧ p < (2 * 558 + 1) ^ 2 - 2 * 558 :=
  ⟨1245479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 559 ^ 2 + 1 ≤ p ∧ p < (2 * 559 + 1) ^ 2 - 2 * 559 :=
  ⟨1249939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 560 ^ 2 + 1 ≤ p ∧ p < (2 * 560 + 1) ^ 2 - 2 * 560 :=
  ⟨1254427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 561 ^ 2 + 1 ≤ p ∧ p < (2 * 561 + 1) ^ 2 - 2 * 561 :=
  ⟨1258889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 562 ^ 2 + 1 ≤ p ∧ p < (2 * 562 + 1) ^ 2 - 2 * 562 :=
  ⟨1263377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 563 ^ 2 + 1 ≤ p ∧ p < (2 * 563 + 1) ^ 2 - 2 * 563 :=
  ⟨1267883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 564 ^ 2 + 1 ≤ p ∧ p < (2 * 564 + 1) ^ 2 - 2 * 564 :=
  ⟨1272409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 565 ^ 2 + 1 ≤ p ∧ p < (2 * 565 + 1) ^ 2 - 2 * 565 :=
  ⟨1276903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 566 ^ 2 + 1 ≤ p ∧ p < (2 * 566 + 1) ^ 2 - 2 * 566 :=
  ⟨1281431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 567 ^ 2 + 1 ≤ p ∧ p < (2 * 567 + 1) ^ 2 - 2 * 567 :=
  ⟨1285969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 568 ^ 2 + 1 ≤ p ∧ p < (2 * 568 + 1) ^ 2 - 2 * 568 :=
  ⟨1290503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 569 ^ 2 + 1 ≤ p ∧ p < (2 * 569 + 1) ^ 2 - 2 * 569 :=
  ⟨1295051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 570 ^ 2 + 1 ≤ p ∧ p < (2 * 570 + 1) ^ 2 - 2 * 570 :=
  ⟨1299601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 571 ^ 2 + 1 ≤ p ∧ p < (2 * 571 + 1) ^ 2 - 2 * 571 :=
  ⟨1304167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 572 ^ 2 + 1 ≤ p ∧ p < (2 * 572 + 1) ^ 2 - 2 * 572 :=
  ⟨1308737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 573 ^ 2 + 1 ≤ p ∧ p < (2 * 573 + 1) ^ 2 - 2 * 573 :=
  ⟨1313317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 574 ^ 2 + 1 ≤ p ∧ p < (2 * 574 + 1) ^ 2 - 2 * 574 :=
  ⟨1317917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 575 ^ 2 + 1 ≤ p ∧ p < (2 * 575 + 1) ^ 2 - 2 * 575 :=
  ⟨1322501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 576 ^ 2 + 1 ≤ p ∧ p < (2 * 576 + 1) ^ 2 - 2 * 576 :=
  ⟨1327111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 577 ^ 2 + 1 ≤ p ∧ p < (2 * 577 + 1) ^ 2 - 2 * 577 :=
  ⟨1331719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 578 ^ 2 + 1 ≤ p ∧ p < (2 * 578 + 1) ^ 2 - 2 * 578 :=
  ⟨1336337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 579 ^ 2 + 1 ≤ p ∧ p < (2 * 579 + 1) ^ 2 - 2 * 579 :=
  ⟨1340981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 580 ^ 2 + 1 ≤ p ∧ p < (2 * 580 + 1) ^ 2 - 2 * 580 :=
  ⟨1345621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 581 ^ 2 + 1 ≤ p ∧ p < (2 * 581 + 1) ^ 2 - 2 * 581 :=
  ⟨1350247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 582 ^ 2 + 1 ≤ p ∧ p < (2 * 582 + 1) ^ 2 - 2 * 582 :=
  ⟨1354901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 583 ^ 2 + 1 ≤ p ∧ p < (2 * 583 + 1) ^ 2 - 2 * 583 :=
  ⟨1359563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 584 ^ 2 + 1 ≤ p ∧ p < (2 * 584 + 1) ^ 2 - 2 * 584 :=
  ⟨1364239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 585 ^ 2 + 1 ≤ p ∧ p < (2 * 585 + 1) ^ 2 - 2 * 585 :=
  ⟨1368907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 586 ^ 2 + 1 ≤ p ∧ p < (2 * 586 + 1) ^ 2 - 2 * 586 :=
  ⟨1373591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 587 ^ 2 + 1 ≤ p ∧ p < (2 * 587 + 1) ^ 2 - 2 * 587 :=
  ⟨1378277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 588 ^ 2 + 1 ≤ p ∧ p < (2 * 588 + 1) ^ 2 - 2 * 588 :=
  ⟨1382977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 589 ^ 2 + 1 ≤ p ∧ p < (2 * 589 + 1) ^ 2 - 2 * 589 :=
  ⟨1387691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 590 ^ 2 + 1 ≤ p ∧ p < (2 * 590 + 1) ^ 2 - 2 * 590 :=
  ⟨1392407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 591 ^ 2 + 1 ≤ p ∧ p < (2 * 591 + 1) ^ 2 - 2 * 591 :=
  ⟨1397131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 592 ^ 2 + 1 ≤ p ∧ p < (2 * 592 + 1) ^ 2 - 2 * 592 :=
  ⟨1401857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 593 ^ 2 + 1 ≤ p ∧ p < (2 * 593 + 1) ^ 2 - 2 * 593 :=
  ⟨1406609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 594 ^ 2 + 1 ≤ p ∧ p < (2 * 594 + 1) ^ 2 - 2 * 594 :=
  ⟨1411369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 595 ^ 2 + 1 ≤ p ∧ p < (2 * 595 + 1) ^ 2 - 2 * 595 :=
  ⟨1416109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 596 ^ 2 + 1 ≤ p ∧ p < (2 * 596 + 1) ^ 2 - 2 * 596 :=
  ⟨1420879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 597 ^ 2 + 1 ≤ p ∧ p < (2 * 597 + 1) ^ 2 - 2 * 597 :=
  ⟨1425649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 598 ^ 2 + 1 ≤ p ∧ p < (2 * 598 + 1) ^ 2 - 2 * 598 :=
  ⟨1430419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 599 ^ 2 + 1 ≤ p ∧ p < (2 * 599 + 1) ^ 2 - 2 * 599 :=
  ⟨1435219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 600 ^ 2 + 1 ≤ p ∧ p < (2 * 600 + 1) ^ 2 - 2 * 600 :=
  ⟨1440011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 601 ^ 2 + 1 ≤ p ∧ p < (2 * 601 + 1) ^ 2 - 2 * 601 :=
  ⟨1444811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 602 ^ 2 + 1 ≤ p ∧ p < (2 * 602 + 1) ^ 2 - 2 * 602 :=
  ⟨1449619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 603 ^ 2 + 1 ≤ p ∧ p < (2 * 603 + 1) ^ 2 - 2 * 603 :=
  ⟨1454441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 604 ^ 2 + 1 ≤ p ∧ p < (2 * 604 + 1) ^ 2 - 2 * 604 :=
  ⟨1459277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 605 ^ 2 + 1 ≤ p ∧ p < (2 * 605 + 1) ^ 2 - 2 * 605 :=
  ⟨1464101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 606 ^ 2 + 1 ≤ p ∧ p < (2 * 606 + 1) ^ 2 - 2 * 606 :=
  ⟨1468949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 607 ^ 2 + 1 ≤ p ∧ p < (2 * 607 + 1) ^ 2 - 2 * 607 :=
  ⟨1473803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 608 ^ 2 + 1 ≤ p ∧ p < (2 * 608 + 1) ^ 2 - 2 * 608 :=
  ⟨1478663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 609 ^ 2 + 1 ≤ p ∧ p < (2 * 609 + 1) ^ 2 - 2 * 609 :=
  ⟨1483529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 610 ^ 2 + 1 ≤ p ∧ p < (2 * 610 + 1) ^ 2 - 2 * 610 :=
  ⟨1488413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 611 ^ 2 + 1 ≤ p ∧ p < (2 * 611 + 1) ^ 2 - 2 * 611 :=
  ⟨1493291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 612 ^ 2 + 1 ≤ p ∧ p < (2 * 612 + 1) ^ 2 - 2 * 612 :=
  ⟨1498213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 613 ^ 2 + 1 ≤ p ∧ p < (2 * 613 + 1) ^ 2 - 2 * 613 :=
  ⟨1503091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 614 ^ 2 + 1 ≤ p ∧ p < (2 * 614 + 1) ^ 2 - 2 * 614 :=
  ⟨1507993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 615 ^ 2 + 1 ≤ p ∧ p < (2 * 615 + 1) ^ 2 - 2 * 615 :=
  ⟨1512923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 616 ^ 2 + 1 ≤ p ∧ p < (2 * 616 + 1) ^ 2 - 2 * 616 :=
  ⟨1517837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 617 ^ 2 + 1 ≤ p ∧ p < (2 * 617 + 1) ^ 2 - 2 * 617 :=
  ⟨1522769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 618 ^ 2 + 1 ≤ p ∧ p < (2 * 618 + 1) ^ 2 - 2 * 618 :=
  ⟨1527703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 619 ^ 2 + 1 ≤ p ∧ p < (2 * 619 + 1) ^ 2 - 2 * 619 :=
  ⟨1532647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 620 ^ 2 + 1 ≤ p ∧ p < (2 * 620 + 1) ^ 2 - 2 * 620 :=
  ⟨1537607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 621 ^ 2 + 1 ≤ p ∧ p < (2 * 621 + 1) ^ 2 - 2 * 621 :=
  ⟨1542571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 622 ^ 2 + 1 ≤ p ∧ p < (2 * 622 + 1) ^ 2 - 2 * 622 :=
  ⟨1547537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 623 ^ 2 + 1 ≤ p ∧ p < (2 * 623 + 1) ^ 2 - 2 * 623 :=
  ⟨1552517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 624 ^ 2 + 1 ≤ p ∧ p < (2 * 624 + 1) ^ 2 - 2 * 624 :=
  ⟨1557509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 625 ^ 2 + 1 ≤ p ∧ p < (2 * 625 + 1) ^ 2 - 2 * 625 :=
  ⟨1562513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 626 ^ 2 + 1 ≤ p ∧ p < (2 * 626 + 1) ^ 2 - 2 * 626 :=
  ⟨1567513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 627 ^ 2 + 1 ≤ p ∧ p < (2 * 627 + 1) ^ 2 - 2 * 627 :=
  ⟨1572521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 628 ^ 2 + 1 ≤ p ∧ p < (2 * 628 + 1) ^ 2 - 2 * 628 :=
  ⟨1577539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 629 ^ 2 + 1 ≤ p ∧ p < (2 * 629 + 1) ^ 2 - 2 * 629 :=
  ⟨1582573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 630 ^ 2 + 1 ≤ p ∧ p < (2 * 630 + 1) ^ 2 - 2 * 630 :=
  ⟨1587611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 631 ^ 2 + 1 ≤ p ∧ p < (2 * 631 + 1) ^ 2 - 2 * 631 :=
  ⟨1592653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 632 ^ 2 + 1 ≤ p ∧ p < (2 * 632 + 1) ^ 2 - 2 * 632 :=
  ⟨1597699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 633 ^ 2 + 1 ≤ p ∧ p < (2 * 633 + 1) ^ 2 - 2 * 633 :=
  ⟨1602761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 634 ^ 2 + 1 ≤ p ∧ p < (2 * 634 + 1) ^ 2 - 2 * 634 :=
  ⟨1607831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 635 ^ 2 + 1 ≤ p ∧ p < (2 * 635 + 1) ^ 2 - 2 * 635 :=
  ⟨1612903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 636 ^ 2 + 1 ≤ p ∧ p < (2 * 636 + 1) ^ 2 - 2 * 636 :=
  ⟨1617989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 637 ^ 2 + 1 ≤ p ∧ p < (2 * 637 + 1) ^ 2 - 2 * 637 :=
  ⟨1623077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 638 ^ 2 + 1 ≤ p ∧ p < (2 * 638 + 1) ^ 2 - 2 * 638 :=
  ⟨1628177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 639 ^ 2 + 1 ≤ p ∧ p < (2 * 639 + 1) ^ 2 - 2 * 639 :=
  ⟨1633319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 640 ^ 2 + 1 ≤ p ∧ p < (2 * 640 + 1) ^ 2 - 2 * 640 :=
  ⟨1638431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 641 ^ 2 + 1 ≤ p ∧ p < (2 * 641 + 1) ^ 2 - 2 * 641 :=
  ⟨1643539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 642 ^ 2 + 1 ≤ p ∧ p < (2 * 642 + 1) ^ 2 - 2 * 642 :=
  ⟨1648697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 643 ^ 2 + 1 ≤ p ∧ p < (2 * 643 + 1) ^ 2 - 2 * 643 :=
  ⟨1653853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 644 ^ 2 + 1 ≤ p ∧ p < (2 * 644 + 1) ^ 2 - 2 * 644 :=
  ⟨1658957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 645 ^ 2 + 1 ≤ p ∧ p < (2 * 645 + 1) ^ 2 - 2 * 645 :=
  ⟨1664101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 646 ^ 2 + 1 ≤ p ∧ p < (2 * 646 + 1) ^ 2 - 2 * 646 :=
  ⟨1669279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 647 ^ 2 + 1 ≤ p ∧ p < (2 * 647 + 1) ^ 2 - 2 * 647 :=
  ⟨1674437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 648 ^ 2 + 1 ≤ p ∧ p < (2 * 648 + 1) ^ 2 - 2 * 648 :=
  ⟨1679627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 649 ^ 2 + 1 ≤ p ∧ p < (2 * 649 + 1) ^ 2 - 2 * 649 :=
  ⟨1684829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ p : ℕ, Nat.Prime p ∧ 4 * 650 ^ 2 + 1 ≤ p ∧ p < (2 * 650 + 1) ^ 2 - 2 * 650 :=
  ⟨1690009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_501_520 (m : ℕ) (hlo : 501 ≤ m) (hhi : m ≤ 520) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
private theorem exists_block_521_540 (m : ℕ) (hlo : 521 ≤ m) (hhi : m ≤ 540) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
private theorem exists_block_541_560 (m : ℕ) (hlo : 541 ≤ m) (hhi : m ≤ 560) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
private theorem exists_block_561_580 (m : ℕ) (hlo : 561 ≤ m) (hhi : m ≤ 580) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
private theorem exists_block_581_600 (m : ℕ) (hlo : 581 ≤ m) (hhi : m ≤ 600) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
private theorem exists_block_601_620 (m : ℕ) (hlo : 601 ≤ m) (hhi : m ≤ 620) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
private theorem exists_block_621_640 (m : ℕ) (hlo : 621 ≤ m) (hhi : m ≤ 640) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
private theorem exists_block_641_650 (m : ℕ) (hlo : 641 ≤ m) (hhi : m ≤ 650) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  interval_cases m
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650

private theorem exists_of_range (m : ℕ) (hn : 500 < m) (hN : m ≤ 650) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  rcases Nat.lt_or_ge m 521 with h521 | h521
  · exact exists_block_501_520 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge m 541 with h541 | h541
  · exact exists_block_521_540 m h521 (Nat.lt_succ_iff.mp h541)
  rcases Nat.lt_or_ge m 561 with h561 | h561
  · exact exists_block_541_560 m h541 (Nat.lt_succ_iff.mp h561)
  rcases Nat.lt_or_ge m 581 with h581 | h581
  · exact exists_block_561_580 m h561 (Nat.lt_succ_iff.mp h581)
  rcases Nat.lt_or_ge m 601 with h601 | h601
  · exact exists_block_581_600 m h581 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge m 621 with h621 | h621
  · exact exists_block_601_620 m h601 (Nat.lt_succ_iff.mp h621)
  rcases Nat.lt_or_ge m 641 with h641 | h641
  · exact exists_block_621_640 m h621 (Nat.lt_succ_iff.mp h641)
  exact exists_block_641_650 m h641 hN

def H1 : Prop :=
  ∀ m : ℕ, 500 < m → m ≤ 650 → ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m

def H2 : Prop :=
  ∀ m : ℕ, 650 < m → ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a159802_R1.H2 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 650 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a159802_R1_H2_R1
