import OMAReductions.R_oeis_a243374_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a243374.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a243374_R1_H2_R1_H2_R1

open OMA.S_oeis_a243374

private theorem exists_501 (hd : 501 % 10 = 1 ∨ 501 % 10 = 3 ∨ 501 % 10 = 7 ∨ 501 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 501 k).Prime ∧ (cat k 501).Prime :=
  ⟨19, by norm_num, by rw [show cat 501 19 = 50119 by decide]; norm_num, by rw [show cat 19 501 = 19501 by decide]; norm_num⟩
private theorem exists_502 (hd : 502 % 10 = 1 ∨ 502 % 10 = 3 ∨ 502 % 10 = 7 ∨ 502 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 502 k).Prime ∧ (cat k 502).Prime :=
  by omega
private theorem exists_503 (hd : 503 % 10 = 1 ∨ 503 % 10 = 3 ∨ 503 % 10 = 7 ∨ 503 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 503 k).Prime ∧ (cat k 503).Prime :=
  ⟨11, by norm_num, by rw [show cat 503 11 = 50311 by decide]; norm_num, by rw [show cat 11 503 = 11503 by decide]; norm_num⟩
private theorem exists_504 (hd : 504 % 10 = 1 ∨ 504 % 10 = 3 ∨ 504 % 10 = 7 ∨ 504 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 504 k).Prime ∧ (cat k 504).Prime :=
  by omega
private theorem exists_505 (hd : 505 % 10 = 1 ∨ 505 % 10 = 3 ∨ 505 % 10 = 7 ∨ 505 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 505 k).Prime ∧ (cat k 505).Prime :=
  by omega
private theorem exists_506 (hd : 506 % 10 = 1 ∨ 506 % 10 = 3 ∨ 506 % 10 = 7 ∨ 506 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 506 k).Prime ∧ (cat k 506).Prime :=
  by omega
private theorem exists_507 (hd : 507 % 10 = 1 ∨ 507 % 10 = 3 ∨ 507 % 10 = 7 ∨ 507 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 507 k).Prime ∧ (cat k 507).Prime :=
  ⟨7, by norm_num, by rw [show cat 507 7 = 5077 by decide]; norm_num, by rw [show cat 7 507 = 7507 by decide]; norm_num⟩
private theorem exists_508 (hd : 508 % 10 = 1 ∨ 508 % 10 = 3 ∨ 508 % 10 = 7 ∨ 508 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 508 k).Prime ∧ (cat k 508).Prime :=
  by omega
private theorem exists_509 (hd : 509 % 10 = 1 ∨ 509 % 10 = 3 ∨ 509 % 10 = 7 ∨ 509 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 509 k).Prime ∧ (cat k 509).Prime :=
  ⟨23, by norm_num, by rw [show cat 509 23 = 50923 by decide]; norm_num, by rw [show cat 23 509 = 23509 by decide]; norm_num⟩
private theorem exists_510 (hd : 510 % 10 = 1 ∨ 510 % 10 = 3 ∨ 510 % 10 = 7 ∨ 510 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 510 k).Prime ∧ (cat k 510).Prime :=
  by omega
private theorem exists_511 (hd : 511 % 10 = 1 ∨ 511 % 10 = 3 ∨ 511 % 10 = 7 ∨ 511 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 511 k).Prime ∧ (cat k 511).Prime :=
  ⟨3, by norm_num, by rw [show cat 511 3 = 5113 by decide]; norm_num, by rw [show cat 3 511 = 3511 by decide]; norm_num⟩
private theorem exists_512 (hd : 512 % 10 = 1 ∨ 512 % 10 = 3 ∨ 512 % 10 = 7 ∨ 512 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 512 k).Prime ∧ (cat k 512).Prime :=
  by omega
private theorem exists_513 (hd : 513 % 10 = 1 ∨ 513 % 10 = 3 ∨ 513 % 10 = 7 ∨ 513 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 513 k).Prime ∧ (cat k 513).Prime :=
  ⟨41, by norm_num, by rw [show cat 513 41 = 51341 by decide]; norm_num, by rw [show cat 41 513 = 41513 by decide]; norm_num⟩
private theorem exists_514 (hd : 514 % 10 = 1 ∨ 514 % 10 = 3 ∨ 514 % 10 = 7 ∨ 514 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 514 k).Prime ∧ (cat k 514).Prime :=
  by omega
private theorem exists_515 (hd : 515 % 10 = 1 ∨ 515 % 10 = 3 ∨ 515 % 10 = 7 ∨ 515 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 515 k).Prime ∧ (cat k 515).Prime :=
  by omega
private theorem exists_516 (hd : 516 % 10 = 1 ∨ 516 % 10 = 3 ∨ 516 % 10 = 7 ∨ 516 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 516 k).Prime ∧ (cat k 516).Prime :=
  by omega
private theorem exists_517 (hd : 517 % 10 = 1 ∨ 517 % 10 = 3 ∨ 517 % 10 = 7 ∨ 517 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 517 k).Prime ∧ (cat k 517).Prime :=
  ⟨21, by norm_num, by rw [show cat 517 21 = 51721 by decide]; norm_num, by rw [show cat 21 517 = 21517 by decide]; norm_num⟩
private theorem exists_518 (hd : 518 % 10 = 1 ∨ 518 % 10 = 3 ∨ 518 % 10 = 7 ∨ 518 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 518 k).Prime ∧ (cat k 518).Prime :=
  by omega
private theorem exists_519 (hd : 519 % 10 = 1 ∨ 519 % 10 = 3 ∨ 519 % 10 = 7 ∨ 519 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 519 k).Prime ∧ (cat k 519).Prime :=
  ⟨41, by norm_num, by rw [show cat 519 41 = 51941 by decide]; norm_num, by rw [show cat 41 519 = 41519 by decide]; norm_num⟩
private theorem exists_520 (hd : 520 % 10 = 1 ∨ 520 % 10 = 3 ∨ 520 % 10 = 7 ∨ 520 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 520 k).Prime ∧ (cat k 520).Prime :=
  by omega
private theorem exists_521 (hd : 521 % 10 = 1 ∨ 521 % 10 = 3 ∨ 521 % 10 = 7 ∨ 521 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 521 k).Prime ∧ (cat k 521).Prime :=
  ⟨21, by norm_num, by rw [show cat 521 21 = 52121 by decide]; norm_num, by rw [show cat 21 521 = 21521 by decide]; norm_num⟩
private theorem exists_522 (hd : 522 % 10 = 1 ∨ 522 % 10 = 3 ∨ 522 % 10 = 7 ∨ 522 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 522 k).Prime ∧ (cat k 522).Prime :=
  by omega
private theorem exists_523 (hd : 523 % 10 = 1 ∨ 523 % 10 = 3 ∨ 523 % 10 = 7 ∨ 523 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 523 k).Prime ∧ (cat k 523).Prime :=
  ⟨1, by norm_num, by rw [show cat 523 1 = 5231 by decide]; norm_num, by rw [show cat 1 523 = 1523 by decide]; norm_num⟩
private theorem exists_524 (hd : 524 % 10 = 1 ∨ 524 % 10 = 3 ∨ 524 % 10 = 7 ∨ 524 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 524 k).Prime ∧ (cat k 524).Prime :=
  by omega
private theorem exists_525 (hd : 525 % 10 = 1 ∨ 525 % 10 = 3 ∨ 525 % 10 = 7 ∨ 525 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 525 k).Prime ∧ (cat k 525).Prime :=
  by omega
private theorem exists_526 (hd : 526 % 10 = 1 ∨ 526 % 10 = 3 ∨ 526 % 10 = 7 ∨ 526 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 526 k).Prime ∧ (cat k 526).Prime :=
  by omega
private theorem exists_527 (hd : 527 % 10 = 1 ∨ 527 % 10 = 3 ∨ 527 % 10 = 7 ∨ 527 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 527 k).Prime ∧ (cat k 527).Prime :=
  ⟨3, by norm_num, by rw [show cat 527 3 = 5273 by decide]; norm_num, by rw [show cat 3 527 = 3527 by decide]; norm_num⟩
private theorem exists_528 (hd : 528 % 10 = 1 ∨ 528 % 10 = 3 ∨ 528 % 10 = 7 ∨ 528 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 528 k).Prime ∧ (cat k 528).Prime :=
  by omega
private theorem exists_529 (hd : 529 % 10 = 1 ∨ 529 % 10 = 3 ∨ 529 % 10 = 7 ∨ 529 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 529 k).Prime ∧ (cat k 529).Prime :=
  ⟨7, by norm_num, by rw [show cat 529 7 = 5297 by decide]; norm_num, by rw [show cat 7 529 = 7529 by decide]; norm_num⟩
private theorem exists_530 (hd : 530 % 10 = 1 ∨ 530 % 10 = 3 ∨ 530 % 10 = 7 ∨ 530 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 530 k).Prime ∧ (cat k 530).Prime :=
  by omega
private theorem exists_531 (hd : 531 % 10 = 1 ∨ 531 % 10 = 3 ∨ 531 % 10 = 7 ∨ 531 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 531 k).Prime ∧ (cat k 531).Prime :=
  ⟨29, by norm_num, by rw [show cat 531 29 = 53129 by decide]; norm_num, by rw [show cat 29 531 = 29531 by decide]; norm_num⟩
private theorem exists_532 (hd : 532 % 10 = 1 ∨ 532 % 10 = 3 ∨ 532 % 10 = 7 ∨ 532 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 532 k).Prime ∧ (cat k 532).Prime :=
  by omega
private theorem exists_533 (hd : 533 % 10 = 1 ∨ 533 % 10 = 3 ∨ 533 % 10 = 7 ∨ 533 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 533 k).Prime ∧ (cat k 533).Prime :=
  ⟨3, by norm_num, by rw [show cat 533 3 = 5333 by decide]; norm_num, by rw [show cat 3 533 = 3533 by decide]; norm_num⟩
private theorem exists_534 (hd : 534 % 10 = 1 ∨ 534 % 10 = 3 ∨ 534 % 10 = 7 ∨ 534 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 534 k).Prime ∧ (cat k 534).Prime :=
  by omega
private theorem exists_535 (hd : 535 % 10 = 1 ∨ 535 % 10 = 3 ∨ 535 % 10 = 7 ∨ 535 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 535 k).Prime ∧ (cat k 535).Prime :=
  by omega
private theorem exists_536 (hd : 536 % 10 = 1 ∨ 536 % 10 = 3 ∨ 536 % 10 = 7 ∨ 536 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 536 k).Prime ∧ (cat k 536).Prime :=
  by omega
private theorem exists_537 (hd : 537 % 10 = 1 ∨ 537 % 10 = 3 ∨ 537 % 10 = 7 ∨ 537 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 537 k).Prime ∧ (cat k 537).Prime :=
  ⟨83, by norm_num, by rw [show cat 537 83 = 53783 by decide]; norm_num, by rw [show cat 83 537 = 83537 by decide]; norm_num⟩
private theorem exists_538 (hd : 538 % 10 = 1 ∨ 538 % 10 = 3 ∨ 538 % 10 = 7 ∨ 538 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 538 k).Prime ∧ (cat k 538).Prime :=
  by omega
private theorem exists_539 (hd : 539 % 10 = 1 ∨ 539 % 10 = 3 ∨ 539 % 10 = 7 ∨ 539 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 539 k).Prime ∧ (cat k 539).Prime :=
  ⟨3, by norm_num, by rw [show cat 539 3 = 5393 by decide]; norm_num, by rw [show cat 3 539 = 3539 by decide]; norm_num⟩
private theorem exists_540 (hd : 540 % 10 = 1 ∨ 540 % 10 = 3 ∨ 540 % 10 = 7 ∨ 540 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 540 k).Prime ∧ (cat k 540).Prime :=
  by omega
private theorem exists_541 (hd : 541 % 10 = 1 ∨ 541 % 10 = 3 ∨ 541 % 10 = 7 ∨ 541 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 541 k).Prime ∧ (cat k 541).Prime :=
  ⟨3, by norm_num, by rw [show cat 541 3 = 5413 by decide]; norm_num, by rw [show cat 3 541 = 3541 by decide]; norm_num⟩
private theorem exists_542 (hd : 542 % 10 = 1 ∨ 542 % 10 = 3 ∨ 542 % 10 = 7 ∨ 542 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 542 k).Prime ∧ (cat k 542).Prime :=
  by omega
private theorem exists_543 (hd : 543 % 10 = 1 ∨ 543 % 10 = 3 ∨ 543 % 10 = 7 ∨ 543 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 543 k).Prime ∧ (cat k 543).Prime :=
  ⟨1, by norm_num, by rw [show cat 543 1 = 5431 by decide]; norm_num, by rw [show cat 1 543 = 1543 by decide]; norm_num⟩
private theorem exists_544 (hd : 544 % 10 = 1 ∨ 544 % 10 = 3 ∨ 544 % 10 = 7 ∨ 544 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 544 k).Prime ∧ (cat k 544).Prime :=
  by omega
private theorem exists_545 (hd : 545 % 10 = 1 ∨ 545 % 10 = 3 ∨ 545 % 10 = 7 ∨ 545 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 545 k).Prime ∧ (cat k 545).Prime :=
  by omega
private theorem exists_546 (hd : 546 % 10 = 1 ∨ 546 % 10 = 3 ∨ 546 % 10 = 7 ∨ 546 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 546 k).Prime ∧ (cat k 546).Prime :=
  by omega
private theorem exists_547 (hd : 547 % 10 = 1 ∨ 547 % 10 = 3 ∨ 547 % 10 = 7 ∨ 547 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 547 k).Prime ∧ (cat k 547).Prime :=
  ⟨7, by norm_num, by rw [show cat 547 7 = 5477 by decide]; norm_num, by rw [show cat 7 547 = 7547 by decide]; norm_num⟩
private theorem exists_548 (hd : 548 % 10 = 1 ∨ 548 % 10 = 3 ∨ 548 % 10 = 7 ∨ 548 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 548 k).Prime ∧ (cat k 548).Prime :=
  by omega
private theorem exists_549 (hd : 549 % 10 = 1 ∨ 549 % 10 = 3 ∨ 549 % 10 = 7 ∨ 549 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 549 k).Prime ∧ (cat k 549).Prime :=
  ⟨41, by norm_num, by rw [show cat 549 41 = 54941 by decide]; norm_num, by rw [show cat 41 549 = 41549 by decide]; norm_num⟩
private theorem exists_550 (hd : 550 % 10 = 1 ∨ 550 % 10 = 3 ∨ 550 % 10 = 7 ∨ 550 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 550 k).Prime ∧ (cat k 550).Prime :=
  by omega
private theorem exists_551 (hd : 551 % 10 = 1 ∨ 551 % 10 = 3 ∨ 551 % 10 = 7 ∨ 551 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 551 k).Prime ∧ (cat k 551).Prime :=
  ⟨9, by norm_num, by rw [show cat 551 9 = 5519 by decide]; norm_num, by rw [show cat 9 551 = 9551 by decide]; norm_num⟩
private theorem exists_552 (hd : 552 % 10 = 1 ∨ 552 % 10 = 3 ∨ 552 % 10 = 7 ∨ 552 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 552 k).Prime ∧ (cat k 552).Prime :=
  by omega
private theorem exists_553 (hd : 553 % 10 = 1 ∨ 553 % 10 = 3 ∨ 553 % 10 = 7 ∨ 553 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 553 k).Prime ∧ (cat k 553).Prime :=
  ⟨1, by norm_num, by rw [show cat 553 1 = 5531 by decide]; norm_num, by rw [show cat 1 553 = 1553 by decide]; norm_num⟩
private theorem exists_554 (hd : 554 % 10 = 1 ∨ 554 % 10 = 3 ∨ 554 % 10 = 7 ∨ 554 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 554 k).Prime ∧ (cat k 554).Prime :=
  by omega
private theorem exists_555 (hd : 555 % 10 = 1 ∨ 555 % 10 = 3 ∨ 555 % 10 = 7 ∨ 555 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 555 k).Prime ∧ (cat k 555).Prime :=
  by omega
private theorem exists_556 (hd : 556 % 10 = 1 ∨ 556 % 10 = 3 ∨ 556 % 10 = 7 ∨ 556 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 556 k).Prime ∧ (cat k 556).Prime :=
  by omega
private theorem exists_557 (hd : 557 % 10 = 1 ∨ 557 % 10 = 3 ∨ 557 % 10 = 7 ∨ 557 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 557 k).Prime ∧ (cat k 557).Prime :=
  ⟨3, by norm_num, by rw [show cat 557 3 = 5573 by decide]; norm_num, by rw [show cat 3 557 = 3557 by decide]; norm_num⟩
private theorem exists_558 (hd : 558 % 10 = 1 ∨ 558 % 10 = 3 ∨ 558 % 10 = 7 ∨ 558 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 558 k).Prime ∧ (cat k 558).Prime :=
  by omega
private theorem exists_559 (hd : 559 % 10 = 1 ∨ 559 % 10 = 3 ∨ 559 % 10 = 7 ∨ 559 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 559 k).Prime ∧ (cat k 559).Prime :=
  ⟨1, by norm_num, by rw [show cat 559 1 = 5591 by decide]; norm_num, by rw [show cat 1 559 = 1559 by decide]; norm_num⟩
private theorem exists_560 (hd : 560 % 10 = 1 ∨ 560 % 10 = 3 ∨ 560 % 10 = 7 ∨ 560 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 560 k).Prime ∧ (cat k 560).Prime :=
  by omega
private theorem exists_561 (hd : 561 % 10 = 1 ∨ 561 % 10 = 3 ∨ 561 % 10 = 7 ∨ 561 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 561 k).Prime ∧ (cat k 561).Prime :=
  ⟨23, by norm_num, by rw [show cat 561 23 = 56123 by decide]; norm_num, by rw [show cat 23 561 = 23561 by decide]; norm_num⟩
private theorem exists_562 (hd : 562 % 10 = 1 ∨ 562 % 10 = 3 ∨ 562 % 10 = 7 ∨ 562 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 562 k).Prime ∧ (cat k 562).Prime :=
  by omega
private theorem exists_563 (hd : 563 % 10 = 1 ∨ 563 % 10 = 3 ∨ 563 % 10 = 7 ∨ 563 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 563 k).Prime ∧ (cat k 563).Prime :=
  ⟨33, by norm_num, by rw [show cat 563 33 = 56333 by decide]; norm_num, by rw [show cat 33 563 = 33563 by decide]; norm_num⟩
private theorem exists_564 (hd : 564 % 10 = 1 ∨ 564 % 10 = 3 ∨ 564 % 10 = 7 ∨ 564 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 564 k).Prime ∧ (cat k 564).Prime :=
  by omega
private theorem exists_565 (hd : 565 % 10 = 1 ∨ 565 % 10 = 3 ∨ 565 % 10 = 7 ∨ 565 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 565 k).Prime ∧ (cat k 565).Prime :=
  by omega
private theorem exists_566 (hd : 566 % 10 = 1 ∨ 566 % 10 = 3 ∨ 566 % 10 = 7 ∨ 566 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 566 k).Prime ∧ (cat k 566).Prime :=
  by omega
private theorem exists_567 (hd : 567 % 10 = 1 ∨ 567 % 10 = 3 ∨ 567 % 10 = 7 ∨ 567 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 567 k).Prime ∧ (cat k 567).Prime :=
  ⟨13, by norm_num, by rw [show cat 567 13 = 56713 by decide]; norm_num, by rw [show cat 13 567 = 13567 by decide]; norm_num⟩
private theorem exists_568 (hd : 568 % 10 = 1 ∨ 568 % 10 = 3 ∨ 568 % 10 = 7 ∨ 568 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 568 k).Prime ∧ (cat k 568).Prime :=
  by omega
private theorem exists_569 (hd : 569 % 10 = 1 ∨ 569 % 10 = 3 ∨ 569 % 10 = 7 ∨ 569 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 569 k).Prime ∧ (cat k 569).Prime :=
  ⟨21, by norm_num, by rw [show cat 569 21 = 56921 by decide]; norm_num, by rw [show cat 21 569 = 21569 by decide]; norm_num⟩
private theorem exists_570 (hd : 570 % 10 = 1 ∨ 570 % 10 = 3 ∨ 570 % 10 = 7 ∨ 570 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 570 k).Prime ∧ (cat k 570).Prime :=
  by omega
private theorem exists_571 (hd : 571 % 10 = 1 ∨ 571 % 10 = 3 ∨ 571 % 10 = 7 ∨ 571 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 571 k).Prime ∧ (cat k 571).Prime :=
  ⟨1, by norm_num, by rw [show cat 571 1 = 5711 by decide]; norm_num, by rw [show cat 1 571 = 1571 by decide]; norm_num⟩
private theorem exists_572 (hd : 572 % 10 = 1 ∨ 572 % 10 = 3 ∨ 572 % 10 = 7 ∨ 572 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 572 k).Prime ∧ (cat k 572).Prime :=
  by omega
private theorem exists_573 (hd : 573 % 10 = 1 ∨ 573 % 10 = 3 ∨ 573 % 10 = 7 ∨ 573 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 573 k).Prime ∧ (cat k 573).Prime :=
  ⟨7, by norm_num, by rw [show cat 573 7 = 5737 by decide]; norm_num, by rw [show cat 7 573 = 7573 by decide]; norm_num⟩
private theorem exists_574 (hd : 574 % 10 = 1 ∨ 574 % 10 = 3 ∨ 574 % 10 = 7 ∨ 574 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 574 k).Prime ∧ (cat k 574).Prime :=
  by omega
private theorem exists_575 (hd : 575 % 10 = 1 ∨ 575 % 10 = 3 ∨ 575 % 10 = 7 ∨ 575 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 575 k).Prime ∧ (cat k 575).Prime :=
  by omega
private theorem exists_576 (hd : 576 % 10 = 1 ∨ 576 % 10 = 3 ∨ 576 % 10 = 7 ∨ 576 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 576 k).Prime ∧ (cat k 576).Prime :=
  by omega
private theorem exists_577 (hd : 577 % 10 = 1 ∨ 577 % 10 = 3 ∨ 577 % 10 = 7 ∨ 577 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 577 k).Prime ∧ (cat k 577).Prime :=
  ⟨13, by norm_num, by rw [show cat 577 13 = 57713 by decide]; norm_num, by rw [show cat 13 577 = 13577 by decide]; norm_num⟩
private theorem exists_578 (hd : 578 % 10 = 1 ∨ 578 % 10 = 3 ∨ 578 % 10 = 7 ∨ 578 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 578 k).Prime ∧ (cat k 578).Prime :=
  by omega
private theorem exists_579 (hd : 579 % 10 = 1 ∨ 579 % 10 = 3 ∨ 579 % 10 = 7 ∨ 579 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 579 k).Prime ∧ (cat k 579).Prime :=
  ⟨1, by norm_num, by rw [show cat 579 1 = 5791 by decide]; norm_num, by rw [show cat 1 579 = 1579 by decide]; norm_num⟩
private theorem exists_580 (hd : 580 % 10 = 1 ∨ 580 % 10 = 3 ∨ 580 % 10 = 7 ∨ 580 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 580 k).Prime ∧ (cat k 580).Prime :=
  by omega
private theorem exists_581 (hd : 581 % 10 = 1 ∨ 581 % 10 = 3 ∨ 581 % 10 = 7 ∨ 581 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 581 k).Prime ∧ (cat k 581).Prime :=
  ⟨3, by norm_num, by rw [show cat 581 3 = 5813 by decide]; norm_num, by rw [show cat 3 581 = 3581 by decide]; norm_num⟩
private theorem exists_582 (hd : 582 % 10 = 1 ∨ 582 % 10 = 3 ∨ 582 % 10 = 7 ∨ 582 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 582 k).Prime ∧ (cat k 582).Prime :=
  by omega
private theorem exists_583 (hd : 583 % 10 = 1 ∨ 583 % 10 = 3 ∨ 583 % 10 = 7 ∨ 583 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 583 k).Prime ∧ (cat k 583).Prime :=
  ⟨91, by norm_num, by rw [show cat 583 91 = 58391 by decide]; norm_num, by rw [show cat 91 583 = 91583 by decide]; norm_num⟩
private theorem exists_584 (hd : 584 % 10 = 1 ∨ 584 % 10 = 3 ∨ 584 % 10 = 7 ∨ 584 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 584 k).Prime ∧ (cat k 584).Prime :=
  by omega
private theorem exists_585 (hd : 585 % 10 = 1 ∨ 585 % 10 = 3 ∨ 585 % 10 = 7 ∨ 585 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 585 k).Prime ∧ (cat k 585).Prime :=
  by omega
private theorem exists_586 (hd : 586 % 10 = 1 ∨ 586 % 10 = 3 ∨ 586 % 10 = 7 ∨ 586 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 586 k).Prime ∧ (cat k 586).Prime :=
  by omega
private theorem exists_587 (hd : 587 % 10 = 1 ∨ 587 % 10 = 3 ∨ 587 % 10 = 7 ∨ 587 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 587 k).Prime ∧ (cat k 587).Prime :=
  ⟨9, by norm_num, by rw [show cat 587 9 = 5879 by decide]; norm_num, by rw [show cat 9 587 = 9587 by decide]; norm_num⟩
private theorem exists_588 (hd : 588 % 10 = 1 ∨ 588 % 10 = 3 ∨ 588 % 10 = 7 ∨ 588 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 588 k).Prime ∧ (cat k 588).Prime :=
  by omega
private theorem exists_589 (hd : 589 % 10 = 1 ∨ 589 % 10 = 3 ∨ 589 % 10 = 7 ∨ 589 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 589 k).Prime ∧ (cat k 589).Prime :=
  ⟨7, by norm_num, by rw [show cat 589 7 = 5897 by decide]; norm_num, by rw [show cat 7 589 = 7589 by decide]; norm_num⟩
private theorem exists_590 (hd : 590 % 10 = 1 ∨ 590 % 10 = 3 ∨ 590 % 10 = 7 ∨ 590 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 590 k).Prime ∧ (cat k 590).Prime :=
  by omega
private theorem exists_591 (hd : 591 % 10 = 1 ∨ 591 % 10 = 3 ∨ 591 % 10 = 7 ∨ 591 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 591 k).Prime ∧ (cat k 591).Prime :=
  ⟨13, by norm_num, by rw [show cat 591 13 = 59113 by decide]; norm_num, by rw [show cat 13 591 = 13591 by decide]; norm_num⟩
private theorem exists_592 (hd : 592 % 10 = 1 ∨ 592 % 10 = 3 ∨ 592 % 10 = 7 ∨ 592 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 592 k).Prime ∧ (cat k 592).Prime :=
  by omega
private theorem exists_593 (hd : 593 % 10 = 1 ∨ 593 % 10 = 3 ∨ 593 % 10 = 7 ∨ 593 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 593 k).Prime ∧ (cat k 593).Prime :=
  ⟨41, by norm_num, by rw [show cat 593 41 = 59341 by decide]; norm_num, by rw [show cat 41 593 = 41593 by decide]; norm_num⟩
private theorem exists_594 (hd : 594 % 10 = 1 ∨ 594 % 10 = 3 ∨ 594 % 10 = 7 ∨ 594 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 594 k).Prime ∧ (cat k 594).Prime :=
  by omega
private theorem exists_595 (hd : 595 % 10 = 1 ∨ 595 % 10 = 3 ∨ 595 % 10 = 7 ∨ 595 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 595 k).Prime ∧ (cat k 595).Prime :=
  by omega
private theorem exists_596 (hd : 596 % 10 = 1 ∨ 596 % 10 = 3 ∨ 596 % 10 = 7 ∨ 596 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 596 k).Prime ∧ (cat k 596).Prime :=
  by omega
private theorem exists_597 (hd : 597 % 10 = 1 ∨ 597 % 10 = 3 ∨ 597 % 10 = 7 ∨ 597 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 597 k).Prime ∧ (cat k 597).Prime :=
  ⟨43, by norm_num, by rw [show cat 597 43 = 59743 by decide]; norm_num, by rw [show cat 43 597 = 43597 by decide]; norm_num⟩
private theorem exists_598 (hd : 598 % 10 = 1 ∨ 598 % 10 = 3 ∨ 598 % 10 = 7 ∨ 598 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 598 k).Prime ∧ (cat k 598).Prime :=
  by omega
private theorem exists_599 (hd : 599 % 10 = 1 ∨ 599 % 10 = 3 ∨ 599 % 10 = 7 ∨ 599 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 599 k).Prime ∧ (cat k 599).Prime :=
  ⟨21, by norm_num, by rw [show cat 599 21 = 59921 by decide]; norm_num, by rw [show cat 21 599 = 21599 by decide]; norm_num⟩
private theorem exists_600 (hd : 600 % 10 = 1 ∨ 600 % 10 = 3 ∨ 600 % 10 = 7 ∨ 600 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 600 k).Prime ∧ (cat k 600).Prime :=
  by omega
private theorem exists_601 (hd : 601 % 10 = 1 ∨ 601 % 10 = 3 ∨ 601 % 10 = 7 ∨ 601 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 601 k).Prime ∧ (cat k 601).Prime :=
  ⟨1, by norm_num, by rw [show cat 601 1 = 6011 by decide]; norm_num, by rw [show cat 1 601 = 1601 by decide]; norm_num⟩
private theorem exists_602 (hd : 602 % 10 = 1 ∨ 602 % 10 = 3 ∨ 602 % 10 = 7 ∨ 602 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 602 k).Prime ∧ (cat k 602).Prime :=
  by omega
private theorem exists_603 (hd : 603 % 10 = 1 ∨ 603 % 10 = 3 ∨ 603 % 10 = 7 ∨ 603 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 603 k).Prime ∧ (cat k 603).Prime :=
  ⟨7, by norm_num, by rw [show cat 603 7 = 6037 by decide]; norm_num, by rw [show cat 7 603 = 7603 by decide]; norm_num⟩
private theorem exists_604 (hd : 604 % 10 = 1 ∨ 604 % 10 = 3 ∨ 604 % 10 = 7 ∨ 604 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 604 k).Prime ∧ (cat k 604).Prime :=
  by omega
private theorem exists_605 (hd : 605 % 10 = 1 ∨ 605 % 10 = 3 ∨ 605 % 10 = 7 ∨ 605 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 605 k).Prime ∧ (cat k 605).Prime :=
  by omega
private theorem exists_606 (hd : 606 % 10 = 1 ∨ 606 % 10 = 3 ∨ 606 % 10 = 7 ∨ 606 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 606 k).Prime ∧ (cat k 606).Prime :=
  by omega
private theorem exists_607 (hd : 607 % 10 = 1 ∨ 607 % 10 = 3 ∨ 607 % 10 = 7 ∨ 607 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 607 k).Prime ∧ (cat k 607).Prime :=
  ⟨3, by norm_num, by rw [show cat 607 3 = 6073 by decide]; norm_num, by rw [show cat 3 607 = 3607 by decide]; norm_num⟩
private theorem exists_608 (hd : 608 % 10 = 1 ∨ 608 % 10 = 3 ∨ 608 % 10 = 7 ∨ 608 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 608 k).Prime ∧ (cat k 608).Prime :=
  by omega
private theorem exists_609 (hd : 609 % 10 = 1 ∨ 609 % 10 = 3 ∨ 609 % 10 = 7 ∨ 609 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 609 k).Prime ∧ (cat k 609).Prime :=
  ⟨1, by norm_num, by rw [show cat 609 1 = 6091 by decide]; norm_num, by rw [show cat 1 609 = 1609 by decide]; norm_num⟩
private theorem exists_610 (hd : 610 % 10 = 1 ∨ 610 % 10 = 3 ∨ 610 % 10 = 7 ∨ 610 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 610 k).Prime ∧ (cat k 610).Prime :=
  by omega
private theorem exists_611 (hd : 611 % 10 = 1 ∨ 611 % 10 = 3 ∨ 611 % 10 = 7 ∨ 611 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 611 k).Prime ∧ (cat k 611).Prime :=
  ⟨21, by norm_num, by rw [show cat 611 21 = 61121 by decide]; norm_num, by rw [show cat 21 611 = 21611 by decide]; norm_num⟩
private theorem exists_612 (hd : 612 % 10 = 1 ∨ 612 % 10 = 3 ∨ 612 % 10 = 7 ∨ 612 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 612 k).Prime ∧ (cat k 612).Prime :=
  by omega
private theorem exists_613 (hd : 613 % 10 = 1 ∨ 613 % 10 = 3 ∨ 613 % 10 = 7 ∨ 613 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 613 k).Prime ∧ (cat k 613).Prime :=
  ⟨1, by norm_num, by rw [show cat 613 1 = 6131 by decide]; norm_num, by rw [show cat 1 613 = 1613 by decide]; norm_num⟩
private theorem exists_614 (hd : 614 % 10 = 1 ∨ 614 % 10 = 3 ∨ 614 % 10 = 7 ∨ 614 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 614 k).Prime ∧ (cat k 614).Prime :=
  by omega
private theorem exists_615 (hd : 615 % 10 = 1 ∨ 615 % 10 = 3 ∨ 615 % 10 = 7 ∨ 615 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 615 k).Prime ∧ (cat k 615).Prime :=
  by omega
private theorem exists_616 (hd : 616 % 10 = 1 ∨ 616 % 10 = 3 ∨ 616 % 10 = 7 ∨ 616 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 616 k).Prime ∧ (cat k 616).Prime :=
  by omega
private theorem exists_617 (hd : 617 % 10 = 1 ∨ 617 % 10 = 3 ∨ 617 % 10 = 7 ∨ 617 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 617 k).Prime ∧ (cat k 617).Prime :=
  ⟨3, by norm_num, by rw [show cat 617 3 = 6173 by decide]; norm_num, by rw [show cat 3 617 = 3617 by decide]; norm_num⟩
private theorem exists_618 (hd : 618 % 10 = 1 ∨ 618 % 10 = 3 ∨ 618 % 10 = 7 ∨ 618 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 618 k).Prime ∧ (cat k 618).Prime :=
  by omega
private theorem exists_619 (hd : 619 % 10 = 1 ∨ 619 % 10 = 3 ∨ 619 % 10 = 7 ∨ 619 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 619 k).Prime ∧ (cat k 619).Prime :=
  ⟨9, by norm_num, by rw [show cat 619 9 = 6199 by decide]; norm_num, by rw [show cat 9 619 = 9619 by decide]; norm_num⟩
private theorem exists_620 (hd : 620 % 10 = 1 ∨ 620 % 10 = 3 ∨ 620 % 10 = 7 ∨ 620 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 620 k).Prime ∧ (cat k 620).Prime :=
  by omega
private theorem exists_621 (hd : 621 % 10 = 1 ∨ 621 % 10 = 3 ∨ 621 % 10 = 7 ∨ 621 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 621 k).Prime ∧ (cat k 621).Prime :=
  ⟨1, by norm_num, by rw [show cat 621 1 = 6211 by decide]; norm_num, by rw [show cat 1 621 = 1621 by decide]; norm_num⟩
private theorem exists_622 (hd : 622 % 10 = 1 ∨ 622 % 10 = 3 ∨ 622 % 10 = 7 ∨ 622 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 622 k).Prime ∧ (cat k 622).Prime :=
  by omega
private theorem exists_623 (hd : 623 % 10 = 1 ∨ 623 % 10 = 3 ∨ 623 % 10 = 7 ∨ 623 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 623 k).Prime ∧ (cat k 623).Prime :=
  ⟨23, by norm_num, by rw [show cat 623 23 = 62323 by decide]; norm_num, by rw [show cat 23 623 = 23623 by decide]; norm_num⟩
private theorem exists_624 (hd : 624 % 10 = 1 ∨ 624 % 10 = 3 ∨ 624 % 10 = 7 ∨ 624 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 624 k).Prime ∧ (cat k 624).Prime :=
  by omega
private theorem exists_625 (hd : 625 % 10 = 1 ∨ 625 % 10 = 3 ∨ 625 % 10 = 7 ∨ 625 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 625 k).Prime ∧ (cat k 625).Prime :=
  by omega
private theorem exists_626 (hd : 626 % 10 = 1 ∨ 626 % 10 = 3 ∨ 626 % 10 = 7 ∨ 626 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 626 k).Prime ∧ (cat k 626).Prime :=
  by omega
private theorem exists_627 (hd : 627 % 10 = 1 ∨ 627 % 10 = 3 ∨ 627 % 10 = 7 ∨ 627 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 627 k).Prime ∧ (cat k 627).Prime :=
  ⟨1, by norm_num, by rw [show cat 627 1 = 6271 by decide]; norm_num, by rw [show cat 1 627 = 1627 by decide]; norm_num⟩
private theorem exists_628 (hd : 628 % 10 = 1 ∨ 628 % 10 = 3 ∨ 628 % 10 = 7 ∨ 628 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 628 k).Prime ∧ (cat k 628).Prime :=
  by omega
private theorem exists_629 (hd : 629 % 10 = 1 ∨ 629 % 10 = 3 ∨ 629 % 10 = 7 ∨ 629 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 629 k).Prime ∧ (cat k 629).Prime :=
  ⟨9, by norm_num, by rw [show cat 629 9 = 6299 by decide]; norm_num, by rw [show cat 9 629 = 9629 by decide]; norm_num⟩
private theorem exists_630 (hd : 630 % 10 = 1 ∨ 630 % 10 = 3 ∨ 630 % 10 = 7 ∨ 630 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 630 k).Prime ∧ (cat k 630).Prime :=
  by omega
private theorem exists_631 (hd : 631 % 10 = 1 ∨ 631 % 10 = 3 ∨ 631 % 10 = 7 ∨ 631 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 631 k).Prime ∧ (cat k 631).Prime :=
  ⟨27, by norm_num, by rw [show cat 631 27 = 63127 by decide]; norm_num, by rw [show cat 27 631 = 27631 by decide]; norm_num⟩
private theorem exists_632 (hd : 632 % 10 = 1 ∨ 632 % 10 = 3 ∨ 632 % 10 = 7 ∨ 632 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 632 k).Prime ∧ (cat k 632).Prime :=
  by omega
private theorem exists_633 (hd : 633 % 10 = 1 ∨ 633 % 10 = 3 ∨ 633 % 10 = 7 ∨ 633 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 633 k).Prime ∧ (cat k 633).Prime :=
  ⟨11, by norm_num, by rw [show cat 633 11 = 63311 by decide]; norm_num, by rw [show cat 11 633 = 11633 by decide]; norm_num⟩
private theorem exists_634 (hd : 634 % 10 = 1 ∨ 634 % 10 = 3 ∨ 634 % 10 = 7 ∨ 634 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 634 k).Prime ∧ (cat k 634).Prime :=
  by omega
private theorem exists_635 (hd : 635 % 10 = 1 ∨ 635 % 10 = 3 ∨ 635 % 10 = 7 ∨ 635 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 635 k).Prime ∧ (cat k 635).Prime :=
  by omega
private theorem exists_636 (hd : 636 % 10 = 1 ∨ 636 % 10 = 3 ∨ 636 % 10 = 7 ∨ 636 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 636 k).Prime ∧ (cat k 636).Prime :=
  by omega
private theorem exists_637 (hd : 637 % 10 = 1 ∨ 637 % 10 = 3 ∨ 637 % 10 = 7 ∨ 637 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 637 k).Prime ∧ (cat k 637).Prime :=
  ⟨3, by norm_num, by rw [show cat 637 3 = 6373 by decide]; norm_num, by rw [show cat 3 637 = 3637 by decide]; norm_num⟩
private theorem exists_638 (hd : 638 % 10 = 1 ∨ 638 % 10 = 3 ∨ 638 % 10 = 7 ∨ 638 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 638 k).Prime ∧ (cat k 638).Prime :=
  by omega
private theorem exists_639 (hd : 639 % 10 = 1 ∨ 639 % 10 = 3 ∨ 639 % 10 = 7 ∨ 639 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 639 k).Prime ∧ (cat k 639).Prime :=
  ⟨7, by norm_num, by rw [show cat 639 7 = 6397 by decide]; norm_num, by rw [show cat 7 639 = 7639 by decide]; norm_num⟩
private theorem exists_640 (hd : 640 % 10 = 1 ∨ 640 % 10 = 3 ∨ 640 % 10 = 7 ∨ 640 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 640 k).Prime ∧ (cat k 640).Prime :=
  by omega
private theorem exists_641 (hd : 641 % 10 = 1 ∨ 641 % 10 = 3 ∨ 641 % 10 = 7 ∨ 641 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 641 k).Prime ∧ (cat k 641).Prime :=
  ⟨57, by norm_num, by rw [show cat 641 57 = 64157 by decide]; norm_num, by rw [show cat 57 641 = 57641 by decide]; norm_num⟩
private theorem exists_642 (hd : 642 % 10 = 1 ∨ 642 % 10 = 3 ∨ 642 % 10 = 7 ∨ 642 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 642 k).Prime ∧ (cat k 642).Prime :=
  by omega
private theorem exists_643 (hd : 643 % 10 = 1 ∨ 643 % 10 = 3 ∨ 643 % 10 = 7 ∨ 643 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 643 k).Prime ∧ (cat k 643).Prime :=
  ⟨73, by norm_num, by rw [show cat 643 73 = 64373 by decide]; norm_num, by rw [show cat 73 643 = 73643 by decide]; norm_num⟩
private theorem exists_644 (hd : 644 % 10 = 1 ∨ 644 % 10 = 3 ∨ 644 % 10 = 7 ∨ 644 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 644 k).Prime ∧ (cat k 644).Prime :=
  by omega
private theorem exists_645 (hd : 645 % 10 = 1 ∨ 645 % 10 = 3 ∨ 645 % 10 = 7 ∨ 645 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 645 k).Prime ∧ (cat k 645).Prime :=
  by omega
private theorem exists_646 (hd : 646 % 10 = 1 ∨ 646 % 10 = 3 ∨ 646 % 10 = 7 ∨ 646 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 646 k).Prime ∧ (cat k 646).Prime :=
  by omega
private theorem exists_647 (hd : 647 % 10 = 1 ∨ 647 % 10 = 3 ∨ 647 % 10 = 7 ∨ 647 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 647 k).Prime ∧ (cat k 647).Prime :=
  ⟨63, by norm_num, by rw [show cat 647 63 = 64763 by decide]; norm_num, by rw [show cat 63 647 = 63647 by decide]; norm_num⟩
private theorem exists_648 (hd : 648 % 10 = 1 ∨ 648 % 10 = 3 ∨ 648 % 10 = 7 ∨ 648 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 648 k).Prime ∧ (cat k 648).Prime :=
  by omega
private theorem exists_649 (hd : 649 % 10 = 1 ∨ 649 % 10 = 3 ∨ 649 % 10 = 7 ∨ 649 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 649 k).Prime ∧ (cat k 649).Prime :=
  ⟨21, by norm_num, by rw [show cat 649 21 = 64921 by decide]; norm_num, by rw [show cat 21 649 = 21649 by decide]; norm_num⟩
private theorem exists_650 (hd : 650 % 10 = 1 ∨ 650 % 10 = 3 ∨ 650 % 10 = 7 ∨ 650 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 650 k).Prime ∧ (cat k 650).Prime :=
  by omega

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_501 h1
  · exact exists_502 h1
  · exact exists_503 h1
  · exact exists_504 h1
  · exact exists_505 h1
  · exact exists_506 h1
  · exact exists_507 h1
  · exact exists_508 h1
  · exact exists_509 h1
  · exact exists_510 h1
  · exact exists_511 h1
  · exact exists_512 h1
  · exact exists_513 h1
  · exact exists_514 h1
  · exact exists_515 h1
  · exact exists_516 h1
  · exact exists_517 h1
  · exact exists_518 h1
  · exact exists_519 h1
  · exact exists_520 h1
  · exact exists_521 h1
  · exact exists_522 h1
  · exact exists_523 h1
  · exact exists_524 h1
  · exact exists_525 h1
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_526 h1
  · exact exists_527 h1
  · exact exists_528 h1
  · exact exists_529 h1
  · exact exists_530 h1
  · exact exists_531 h1
  · exact exists_532 h1
  · exact exists_533 h1
  · exact exists_534 h1
  · exact exists_535 h1
  · exact exists_536 h1
  · exact exists_537 h1
  · exact exists_538 h1
  · exact exists_539 h1
  · exact exists_540 h1
  · exact exists_541 h1
  · exact exists_542 h1
  · exact exists_543 h1
  · exact exists_544 h1
  · exact exists_545 h1
  · exact exists_546 h1
  · exact exists_547 h1
  · exact exists_548 h1
  · exact exists_549 h1
  · exact exists_550 h1
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_551 h1
  · exact exists_552 h1
  · exact exists_553 h1
  · exact exists_554 h1
  · exact exists_555 h1
  · exact exists_556 h1
  · exact exists_557 h1
  · exact exists_558 h1
  · exact exists_559 h1
  · exact exists_560 h1
  · exact exists_561 h1
  · exact exists_562 h1
  · exact exists_563 h1
  · exact exists_564 h1
  · exact exists_565 h1
  · exact exists_566 h1
  · exact exists_567 h1
  · exact exists_568 h1
  · exact exists_569 h1
  · exact exists_570 h1
  · exact exists_571 h1
  · exact exists_572 h1
  · exact exists_573 h1
  · exact exists_574 h1
  · exact exists_575 h1
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_576 h1
  · exact exists_577 h1
  · exact exists_578 h1
  · exact exists_579 h1
  · exact exists_580 h1
  · exact exists_581 h1
  · exact exists_582 h1
  · exact exists_583 h1
  · exact exists_584 h1
  · exact exists_585 h1
  · exact exists_586 h1
  · exact exists_587 h1
  · exact exists_588 h1
  · exact exists_589 h1
  · exact exists_590 h1
  · exact exists_591 h1
  · exact exists_592 h1
  · exact exists_593 h1
  · exact exists_594 h1
  · exact exists_595 h1
  · exact exists_596 h1
  · exact exists_597 h1
  · exact exists_598 h1
  · exact exists_599 h1
  · exact exists_600 h1
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_601 h1
  · exact exists_602 h1
  · exact exists_603 h1
  · exact exists_604 h1
  · exact exists_605 h1
  · exact exists_606 h1
  · exact exists_607 h1
  · exact exists_608 h1
  · exact exists_609 h1
  · exact exists_610 h1
  · exact exists_611 h1
  · exact exists_612 h1
  · exact exists_613 h1
  · exact exists_614 h1
  · exact exists_615 h1
  · exact exists_616 h1
  · exact exists_617 h1
  · exact exists_618 h1
  · exact exists_619 h1
  · exact exists_620 h1
  · exact exists_621 h1
  · exact exists_622 h1
  · exact exists_623 h1
  · exact exists_624 h1
  · exact exists_625 h1
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_626 h1
  · exact exists_627 h1
  · exact exists_628 h1
  · exact exists_629 h1
  · exact exists_630 h1
  · exact exists_631 h1
  · exact exists_632 h1
  · exact exists_633 h1
  · exact exists_634 h1
  · exact exists_635 h1
  · exact exists_636 h1
  · exact exists_637 h1
  · exact exists_638 h1
  · exact exists_639 h1
  · exact exists_640 h1
  · exact exists_641 h1
  · exact exists_642 h1
  · exact exists_643 h1
  · exact exists_644 h1
  · exact exists_645 h1
  · exact exists_646 h1
  · exact exists_647 h1
  · exact exists_648 h1
  · exact exists_649 h1
  · exact exists_650 h1

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0 h1
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0 h1
  exact block_626_650 n h626 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

def H2 : Prop := ∀ n : ℕ, 650 < n → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a243374_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a243374_R1_H2_R1_H2_R1
