import OMAReductions.R_oeis_a353313_R1_H1_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H1.R1.H1.R1 at n = 700 (cases in [551, 700]). -/

namespace OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_551 (hr : 551 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 551 ∧ step^[p] (step^[t] 551) = step^[t] 551 :=
  absurd hr (by decide)
private theorem exists_552 (hr : 552 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 552 ∧ step^[p] (step^[t] 552) = step^[t] 552 :=
  absurd hr (by decide)
private theorem exists_553 (hr : 553 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 553 ∧ step^[p] (step^[t] 553) = step^[t] 553 :=
  absurd hr (by decide)
private theorem exists_554 (hr : 554 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 554 ∧ step^[p] (step^[t] 554) = step^[t] 554 :=
  absurd hr (by decide)
private theorem exists_555 (hr : 555 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 555 ∧ step^[p] (step^[t] 555) = step^[t] 555 :=
  absurd hr (by decide)
private theorem exists_556 (hr : 556 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 556 ∧ step^[p] (step^[t] 556) = step^[t] 556 :=
  absurd hr (by decide)
private theorem exists_557 (hr : 557 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 557 ∧ step^[p] (step^[t] 557) = step^[t] 557 :=
  absurd hr (by decide)
private theorem exists_558 (hr : 558 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 558 ∧ step^[p] (step^[t] 558) = step^[t] 558 :=
  absurd hr (by decide)
private theorem exists_559 (hr : 559 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 559 ∧ step^[p] (step^[t] 559) = step^[t] 559 :=
  absurd hr (by decide)
private theorem exists_560 (hr : 560 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 560 ∧ step^[p] (step^[t] 560) = step^[t] 560 :=
  absurd hr (by decide)
private theorem exists_561 (hr : 561 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 561 ∧ step^[p] (step^[t] 561) = step^[t] 561 :=
  absurd hr (by decide)
private theorem exists_562 (hr : 562 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 562 ∧ step^[p] (step^[t] 562) = step^[t] 562 :=
  absurd hr (by decide)
private theorem exists_563 (hr : 563 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 563 ∧ step^[p] (step^[t] 563) = step^[t] 563 :=
  absurd hr (by decide)
private theorem exists_564 (hr : 564 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 564 ∧ step^[p] (step^[t] 564) = step^[t] 564 :=
  absurd hr (by decide)
private theorem exists_565 (hr : 565 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 565 ∧ step^[p] (step^[t] 565) = step^[t] 565 :=
  absurd hr (by decide)
private theorem exists_566 (hr : 566 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 566 ∧ step^[p] (step^[t] 566) = step^[t] 566 :=
  absurd hr (by decide)
private theorem exists_567 (hr : 567 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 567 ∧ step^[p] (step^[t] 567) = step^[t] 567 :=
  absurd hr (by decide)
private theorem exists_568 (hr : 568 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 568 ∧ step^[p] (step^[t] 568) = step^[t] 568 :=
  absurd hr (by decide)
private theorem exists_569 (hr : 569 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 569 ∧ step^[p] (step^[t] 569) = step^[t] 569 :=
  absurd hr (by decide)
private theorem exists_570 (hr : 570 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 570 ∧ step^[p] (step^[t] 570) = step^[t] 570 :=
  absurd hr (by decide)
private theorem exists_571 (hr : 571 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 571 ∧ step^[p] (step^[t] 571) = step^[t] 571 :=
  absurd hr (by decide)
private theorem exists_572 (hr : 572 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 572 ∧ step^[p] (step^[t] 572) = step^[t] 572 :=
  absurd hr (by decide)
private theorem exists_573 (hr : 573 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 573 ∧ step^[p] (step^[t] 573) = step^[t] 573 :=
  absurd hr (by decide)
private theorem exists_574 (hr : 574 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 574 ∧ step^[p] (step^[t] 574) = step^[t] 574 :=
  absurd hr (by decide)
private theorem exists_575 (hr : 575 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 575 ∧ step^[p] (step^[t] 575) = step^[t] 575 :=
  absurd hr (by decide)
private theorem exists_576 (hr : 576 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 576 ∧ step^[p] (step^[t] 576) = step^[t] 576 :=
  absurd hr (by decide)
private theorem exists_577 (hr : 577 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 577 ∧ step^[p] (step^[t] 577) = step^[t] 577 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 577 = 1976) (by decide : step^[15] 1976 = 33710)) (step_trans (by decide : step^[15] 33710 = 2868269) (by decide : step^[15] 2868269 = 48802445))) (step_trans (step_trans (by decide : step^[15] 48802445 = 33214145) (by decide : step^[15] 33214145 = 2825623978)) (step_trans (by decide : step^[15] 2825623978 = 1923072208) (by decide : step^[15] 1923072208 = 1308810644)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1308810644 = 4453772709) (by decide : step^[15] 4453772709 = 15155814450)) (step_trans (by decide : step^[15] 15155814450 = 2062958535) (by decide : step^[15] 2062958535 = 1404014973))) (step_trans (step_trans (by decide : step^[15] 1404014973 = 4777745044) (by decide : step^[15] 4777745044 = 3251653010)) (step_trans (by decide : step^[15] 3251653010 = 2213020428) (by decide : step^[15] 2213020428 = 7530722669))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7530722669 = 25626416570) (by decide : step^[15] 25626416570 = 87204542665)) (step_trans (by decide : step^[15] 87204542665 = 296749732350) (by decide : step^[15] 296749732350 = 201962881570))) (step_trans (step_trans (by decide : step^[15] 201962881570 = 5498101748) (by decide : step^[15] 5498101748 = 18709578353)) (step_trans (by decide : step^[15] 18709578353 = 101867398) (by decide : step^[15] 101867398 = 43330775950)))) (step_trans (step_trans (step_trans (by decide : step^[15] 43330775950 = 147450990169) (by decide : step^[15] 147450990169 = 2508816657575)) (step_trans (by decide : step^[15] 2508816657575 = 341491692320) (by decide : step^[15] 341491692320 = 46482701553))) (step_trans (step_trans (by decide : step^[15] 46482701553 = 31635345775) (by decide : step^[15] 31635345775 = 861219395)) (step_trans (by decide : step^[15] 861219395 = 2930657284) (by decide : step^[15] 2930657284 = 398911223)))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 398911223 = 10859695) (by decide : step^[15] 10859695 = 36954650)) (step_trans (by decide : step^[15] 36954650 = 25150724) (by decide : step^[15] 25150724 = 17117174))) (step_trans (step_trans (by decide : step^[15] 17117174 = 465990) (by decide : step^[15] 465990 = 1585935)) (step_trans (by decide : step^[15] 1585935 = 8640) (by decide : step^[15] 8640 = 244)))) (step_trans (step_trans (by decide : step^[15] 244 = 935) (by decide : step^[15] 935 = 16023)) (step_trans (by decide : step^[15] 16023 = 54684) (by decide : step^[15] 54684 = 60))))) (by decide : step^[3] 60 = 60)
private theorem exists_578 (hr : 578 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 578 ∧ step^[p] (step^[t] 578) = step^[t] 578 :=
  absurd hr (by decide)
private theorem exists_579 (hr : 579 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 579 ∧ step^[p] (step^[t] 579) = step^[t] 579 :=
  absurd hr (by decide)
private theorem exists_580 (hr : 580 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 580 ∧ step^[p] (step^[t] 580) = step^[t] 580 :=
  absurd hr (by decide)
private theorem exists_581 (hr : 581 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 581 ∧ step^[p] (step^[t] 581) = step^[t] 581 :=
  absurd hr (by decide)
private theorem exists_582 (hr : 582 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 582 ∧ step^[p] (step^[t] 582) = step^[t] 582 :=
  absurd hr (by decide)
private theorem exists_583 (hr : 583 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 583 ∧ step^[p] (step^[t] 583) = step^[t] 583 :=
  absurd hr (by decide)
private theorem exists_584 (hr : 584 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 584 ∧ step^[p] (step^[t] 584) = step^[t] 584 :=
  absurd hr (by decide)
private theorem exists_585 (hr : 585 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 585 ∧ step^[p] (step^[t] 585) = step^[t] 585 :=
  absurd hr (by decide)
private theorem exists_586 (hr : 586 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 586 ∧ step^[p] (step^[t] 586) = step^[t] 586 :=
  absurd hr (by decide)
private theorem exists_587 (hr : 587 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 587 ∧ step^[p] (step^[t] 587) = step^[t] 587 :=
  absurd hr (by decide)
private theorem exists_588 (hr : 588 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 588 ∧ step^[p] (step^[t] 588) = step^[t] 588 :=
  absurd hr (by decide)
private theorem exists_589 (hr : 589 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 589 ∧ step^[p] (step^[t] 589) = step^[t] 589 :=
  absurd hr (by decide)
private theorem exists_590 (hr : 590 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 590 ∧ step^[p] (step^[t] 590) = step^[t] 590 :=
  absurd hr (by decide)
private theorem exists_591 (hr : 591 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 591 ∧ step^[p] (step^[t] 591) = step^[t] 591 :=
  absurd hr (by decide)
private theorem exists_592 (hr : 592 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 592 ∧ step^[p] (step^[t] 592) = step^[t] 592 :=
  absurd hr (by decide)
private theorem exists_593 (hr : 593 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 593 ∧ step^[p] (step^[t] 593) = step^[t] 593 :=
  absurd hr (by decide)
private theorem exists_594 (hr : 594 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 594 ∧ step^[p] (step^[t] 594) = step^[t] 594 :=
  absurd hr (by decide)
private theorem exists_595 (hr : 595 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 595 ∧ step^[p] (step^[t] 595) = step^[t] 595 :=
  absurd hr (by decide)
private theorem exists_596 (hr : 596 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 596 ∧ step^[p] (step^[t] 596) = step^[t] 596 :=
  absurd hr (by decide)
private theorem exists_597 (hr : 597 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 597 ∧ step^[p] (step^[t] 597) = step^[t] 597 :=
  absurd hr (by decide)
private theorem exists_598 (hr : 598 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 598 ∧ step^[p] (step^[t] 598) = step^[t] 598 :=
  absurd hr (by decide)
private theorem exists_599 (hr : 599 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 599 ∧ step^[p] (step^[t] 599) = step^[t] 599 :=
  absurd hr (by decide)
private theorem exists_600 (hr : 600 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 600 ∧ step^[p] (step^[t] 600) = step^[t] 600 :=
  absurd hr (by decide)
private theorem exists_601 (hr : 601 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 601 ∧ step^[p] (step^[t] 601) = step^[t] 601 :=
  absurd hr (by decide)
private theorem exists_602 (hr : 602 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 602 ∧ step^[p] (step^[t] 602) = step^[t] 602 :=
  absurd hr (by decide)
private theorem exists_603 (hr : 603 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 603 ∧ step^[p] (step^[t] 603) = step^[t] 603 :=
  absurd hr (by decide)
private theorem exists_604 (hr : 604 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 604 ∧ step^[p] (step^[t] 604) = step^[t] 604 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 604 = 2075) (by decide : step^[15] 2075 = 1435)) (step_trans (by decide : step^[15] 1435 = 999) (by decide : step^[15] 999 = 35))) (by decide : step^[1] 35 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_605 (hr : 605 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 605 ∧ step^[p] (step^[t] 605) = step^[t] 605 :=
  absurd hr (by decide)
private theorem exists_606 (hr : 606 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 606 ∧ step^[p] (step^[t] 606) = step^[t] 606 :=
  absurd hr (by decide)
private theorem exists_607 (hr : 607 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 607 ∧ step^[p] (step^[t] 607) = step^[t] 607 :=
  absurd hr (by decide)
private theorem exists_608 (hr : 608 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 608 ∧ step^[p] (step^[t] 608) = step^[t] 608 :=
  absurd hr (by decide)
private theorem exists_609 (hr : 609 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 609 ∧ step^[p] (step^[t] 609) = step^[t] 609 :=
  absurd hr (by decide)
private theorem exists_610 (hr : 610 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 610 ∧ step^[p] (step^[t] 610) = step^[t] 610 :=
  absurd hr (by decide)
private theorem exists_611 (hr : 611 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 611 ∧ step^[p] (step^[t] 611) = step^[t] 611 :=
  absurd hr (by decide)
private theorem exists_612 (hr : 612 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 612 ∧ step^[p] (step^[t] 612) = step^[t] 612 :=
  absurd hr (by decide)
private theorem exists_613 (hr : 613 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 613 ∧ step^[p] (step^[t] 613) = step^[t] 613 :=
  absurd hr (by decide)
private theorem exists_614 (hr : 614 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 614 ∧ step^[p] (step^[t] 614) = step^[t] 614 :=
  absurd hr (by decide)
private theorem exists_615 (hr : 615 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 615 ∧ step^[p] (step^[t] 615) = step^[t] 615 :=
  absurd hr (by decide)
private theorem exists_616 (hr : 616 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 616 ∧ step^[p] (step^[t] 616) = step^[t] 616 :=
  absurd hr (by decide)
private theorem exists_617 (hr : 617 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 617 ∧ step^[p] (step^[t] 617) = step^[t] 617 :=
  absurd hr (by decide)
private theorem exists_618 (hr : 618 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 618 ∧ step^[p] (step^[t] 618) = step^[t] 618 :=
  absurd hr (by decide)
private theorem exists_619 (hr : 619 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 619 ∧ step^[p] (step^[t] 619) = step^[t] 619 :=
  absurd hr (by decide)
private theorem exists_620 (hr : 620 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 620 ∧ step^[p] (step^[t] 620) = step^[t] 620 :=
  absurd hr (by decide)
private theorem exists_621 (hr : 621 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 621 ∧ step^[p] (step^[t] 621) = step^[t] 621 :=
  absurd hr (by decide)
private theorem exists_622 (hr : 622 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 622 ∧ step^[p] (step^[t] 622) = step^[t] 622 :=
  absurd hr (by decide)
private theorem exists_623 (hr : 623 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 623 ∧ step^[p] (step^[t] 623) = step^[t] 623 :=
  absurd hr (by decide)
private theorem exists_624 (hr : 624 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 624 ∧ step^[p] (step^[t] 624) = step^[t] 624 :=
  absurd hr (by decide)
private theorem exists_625 (hr : 625 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 625 ∧ step^[p] (step^[t] 625) = step^[t] 625 :=
  absurd hr (by decide)
private theorem exists_626 (hr : 626 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 626 ∧ step^[p] (step^[t] 626) = step^[t] 626 :=
  absurd hr (by decide)
private theorem exists_627 (hr : 627 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 627 ∧ step^[p] (step^[t] 627) = step^[t] 627 :=
  absurd hr (by decide)
private theorem exists_628 (hr : 628 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 628 ∧ step^[p] (step^[t] 628) = step^[t] 628 :=
  absurd hr (by decide)
private theorem exists_629 (hr : 629 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 629 ∧ step^[p] (step^[t] 629) = step^[t] 629 :=
  absurd hr (by decide)
private theorem exists_630 (hr : 630 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 630 ∧ step^[p] (step^[t] 630) = step^[t] 630 :=
  absurd hr (by decide)
private theorem exists_631 (hr : 631 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 631 ∧ step^[p] (step^[t] 631) = step^[t] 631 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 631 = 435) (by decide : step^[15] 435 = 335)) (step_trans (by decide : step^[15] 335 = 28840) (by decide : step^[15] 28840 = 19684))) (step_trans (by decide : step^[15] 19684 = 540) (by decide : step^[2] 540 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_632 (hr : 632 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 632 ∧ step^[p] (step^[t] 632) = step^[t] 632 :=
  absurd hr (by decide)
private theorem exists_633 (hr : 633 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 633 ∧ step^[p] (step^[t] 633) = step^[t] 633 :=
  absurd hr (by decide)
private theorem exists_634 (hr : 634 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 634 ∧ step^[p] (step^[t] 634) = step^[t] 634 :=
  absurd hr (by decide)
private theorem exists_635 (hr : 635 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 635 ∧ step^[p] (step^[t] 635) = step^[t] 635 :=
  absurd hr (by decide)
private theorem exists_636 (hr : 636 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 636 ∧ step^[p] (step^[t] 636) = step^[t] 636 :=
  absurd hr (by decide)
private theorem exists_637 (hr : 637 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 637 ∧ step^[p] (step^[t] 637) = step^[t] 637 :=
  absurd hr (by decide)
private theorem exists_638 (hr : 638 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 638 ∧ step^[p] (step^[t] 638) = step^[t] 638 :=
  absurd hr (by decide)
private theorem exists_639 (hr : 639 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 639 ∧ step^[p] (step^[t] 639) = step^[t] 639 :=
  absurd hr (by decide)
private theorem exists_640 (hr : 640 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 640 ∧ step^[p] (step^[t] 640) = step^[t] 640 :=
  absurd hr (by decide)
private theorem exists_641 (hr : 641 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 641 ∧ step^[p] (step^[t] 641) = step^[t] 641 :=
  absurd hr (by decide)
private theorem exists_642 (hr : 642 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 642 ∧ step^[p] (step^[t] 642) = step^[t] 642 :=
  absurd hr (by decide)
private theorem exists_643 (hr : 643 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 643 ∧ step^[p] (step^[t] 643) = step^[t] 643 :=
  absurd hr (by decide)
private theorem exists_644 (hr : 644 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 644 ∧ step^[p] (step^[t] 644) = step^[t] 644 :=
  absurd hr (by decide)
private theorem exists_645 (hr : 645 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 645 ∧ step^[p] (step^[t] 645) = step^[t] 645 :=
  absurd hr (by decide)
private theorem exists_646 (hr : 646 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 646 ∧ step^[p] (step^[t] 646) = step^[t] 646 :=
  absurd hr (by decide)
private theorem exists_647 (hr : 647 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 647 ∧ step^[p] (step^[t] 647) = step^[t] 647 :=
  absurd hr (by decide)
private theorem exists_648 (hr : 648 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 648 ∧ step^[p] (step^[t] 648) = step^[t] 648 :=
  absurd hr (by decide)
private theorem exists_649 (hr : 649 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 649 ∧ step^[p] (step^[t] 649) = step^[t] 649 :=
  absurd hr (by decide)
private theorem exists_650 (hr : 650 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 650 ∧ step^[p] (step^[t] 650) = step^[t] 650 :=
  absurd hr (by decide)
private theorem exists_651 (hr : 651 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 651 ∧ step^[p] (step^[t] 651) = step^[t] 651 :=
  absurd hr (by decide)
private theorem exists_652 (hr : 652 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 652 ∧ step^[p] (step^[t] 652) = step^[t] 652 :=
  absurd hr (by decide)
private theorem exists_653 (hr : 653 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 653 ∧ step^[p] (step^[t] 653) = step^[t] 653 :=
  absurd hr (by decide)
private theorem exists_654 (hr : 654 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 654 ∧ step^[p] (step^[t] 654) = step^[t] 654 :=
  absurd hr (by decide)
private theorem exists_655 (hr : 655 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 655 ∧ step^[p] (step^[t] 655) = step^[t] 655 :=
  absurd hr (by decide)
private theorem exists_656 (hr : 656 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 656 ∧ step^[p] (step^[t] 656) = step^[t] 656 :=
  absurd hr (by decide)
private theorem exists_657 (hr : 657 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 657 ∧ step^[p] (step^[t] 657) = step^[t] 657 :=
  absurd hr (by decide)
private theorem exists_658 (hr : 658 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 658 ∧ step^[p] (step^[t] 658) = step^[t] 658 :=
  mk_cycle (by omega) (by decide) (by decide : step^[11] 658 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_659 (hr : 659 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 659 ∧ step^[p] (step^[t] 659) = step^[t] 659 :=
  absurd hr (by decide)
private theorem exists_660 (hr : 660 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 660 ∧ step^[p] (step^[t] 660) = step^[t] 660 :=
  absurd hr (by decide)
private theorem exists_661 (hr : 661 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 661 ∧ step^[p] (step^[t] 661) = step^[t] 661 :=
  absurd hr (by decide)
private theorem exists_662 (hr : 662 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 662 ∧ step^[p] (step^[t] 662) = step^[t] 662 :=
  absurd hr (by decide)
private theorem exists_663 (hr : 663 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 663 ∧ step^[p] (step^[t] 663) = step^[t] 663 :=
  absurd hr (by decide)
private theorem exists_664 (hr : 664 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 664 ∧ step^[p] (step^[t] 664) = step^[t] 664 :=
  absurd hr (by decide)
private theorem exists_665 (hr : 665 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 665 ∧ step^[p] (step^[t] 665) = step^[t] 665 :=
  absurd hr (by decide)
private theorem exists_666 (hr : 666 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 666 ∧ step^[p] (step^[t] 666) = step^[t] 666 :=
  absurd hr (by decide)
private theorem exists_667 (hr : 667 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 667 ∧ step^[p] (step^[t] 667) = step^[t] 667 :=
  absurd hr (by decide)
private theorem exists_668 (hr : 668 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 668 ∧ step^[p] (step^[t] 668) = step^[t] 668 :=
  absurd hr (by decide)
private theorem exists_669 (hr : 669 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 669 ∧ step^[p] (step^[t] 669) = step^[t] 669 :=
  absurd hr (by decide)
private theorem exists_670 (hr : 670 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 670 ∧ step^[p] (step^[t] 670) = step^[t] 670 :=
  absurd hr (by decide)
private theorem exists_671 (hr : 671 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 671 ∧ step^[p] (step^[t] 671) = step^[t] 671 :=
  absurd hr (by decide)
private theorem exists_672 (hr : 672 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 672 ∧ step^[p] (step^[t] 672) = step^[t] 672 :=
  absurd hr (by decide)
private theorem exists_673 (hr : 673 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 673 ∧ step^[p] (step^[t] 673) = step^[t] 673 :=
  absurd hr (by decide)
private theorem exists_674 (hr : 674 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 674 ∧ step^[p] (step^[t] 674) = step^[t] 674 :=
  absurd hr (by decide)
private theorem exists_675 (hr : 675 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 675 ∧ step^[p] (step^[t] 675) = step^[t] 675 :=
  absurd hr (by decide)
private theorem exists_676 (hr : 676 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 676 ∧ step^[p] (step^[t] 676) = step^[t] 676 :=
  absurd hr (by decide)
private theorem exists_677 (hr : 677 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 677 ∧ step^[p] (step^[t] 677) = step^[t] 677 :=
  absurd hr (by decide)
private theorem exists_678 (hr : 678 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 678 ∧ step^[p] (step^[t] 678) = step^[t] 678 :=
  absurd hr (by decide)
private theorem exists_679 (hr : 679 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 679 ∧ step^[p] (step^[t] 679) = step^[t] 679 :=
  absurd hr (by decide)
private theorem exists_680 (hr : 680 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 680 ∧ step^[p] (step^[t] 680) = step^[t] 680 :=
  absurd hr (by decide)
private theorem exists_681 (hr : 681 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 681 ∧ step^[p] (step^[t] 681) = step^[t] 681 :=
  absurd hr (by decide)
private theorem exists_682 (hr : 682 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 682 ∧ step^[p] (step^[t] 682) = step^[t] 682 :=
  absurd hr (by decide)
private theorem exists_683 (hr : 683 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 683 ∧ step^[p] (step^[t] 683) = step^[t] 683 :=
  absurd hr (by decide)
private theorem exists_684 (hr : 684 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 684 ∧ step^[p] (step^[t] 684) = step^[t] 684 :=
  absurd hr (by decide)
private theorem exists_685 (hr : 685 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 685 ∧ step^[p] (step^[t] 685) = step^[t] 685 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 685 = 58610) (by decide : step^[15] 58610 = 325)) (by decide : step^[14] 325 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_686 (hr : 686 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 686 ∧ step^[p] (step^[t] 686) = step^[t] 686 :=
  absurd hr (by decide)
private theorem exists_687 (hr : 687 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 687 ∧ step^[p] (step^[t] 687) = step^[t] 687 :=
  absurd hr (by decide)
private theorem exists_688 (hr : 688 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 688 ∧ step^[p] (step^[t] 688) = step^[t] 688 :=
  absurd hr (by decide)
private theorem exists_689 (hr : 689 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 689 ∧ step^[p] (step^[t] 689) = step^[t] 689 :=
  absurd hr (by decide)
private theorem exists_690 (hr : 690 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 690 ∧ step^[p] (step^[t] 690) = step^[t] 690 :=
  absurd hr (by decide)
private theorem exists_691 (hr : 691 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 691 ∧ step^[p] (step^[t] 691) = step^[t] 691 :=
  absurd hr (by decide)
private theorem exists_692 (hr : 692 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 692 ∧ step^[p] (step^[t] 692) = step^[t] 692 :=
  absurd hr (by decide)
private theorem exists_693 (hr : 693 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 693 ∧ step^[p] (step^[t] 693) = step^[t] 693 :=
  absurd hr (by decide)
private theorem exists_694 (hr : 694 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 694 ∧ step^[p] (step^[t] 694) = step^[t] 694 :=
  absurd hr (by decide)
private theorem exists_695 (hr : 695 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 695 ∧ step^[p] (step^[t] 695) = step^[t] 695 :=
  absurd hr (by decide)
private theorem exists_696 (hr : 696 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 696 ∧ step^[p] (step^[t] 696) = step^[t] 696 :=
  absurd hr (by decide)
private theorem exists_697 (hr : 697 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 697 ∧ step^[p] (step^[t] 697) = step^[t] 697 :=
  absurd hr (by decide)
private theorem exists_698 (hr : 698 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 698 ∧ step^[p] (step^[t] 698) = step^[t] 698 :=
  absurd hr (by decide)
private theorem exists_699 (hr : 699 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 699 ∧ step^[p] (step^[t] 699) = step^[t] 699 :=
  absurd hr (by decide)
private theorem exists_700 (hr : 700 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 700 ∧ step^[p] (step^[t] 700) = step^[t] 700 :=
  absurd hr (by decide)

private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0

private theorem of_range (n : ℕ) (hlo : 551 ≤ n) (hN : n ≤ 700) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n hlo (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  exact block_676_700 n h676 hN h0

def H1 : Prop := ∀ n : ℕ, 550 < n → n ≤ 700 → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 700 < n → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 551 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 700
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1
