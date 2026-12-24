import OMAReductions.R_oeis_a237819_R1_H2_R2
import Mathlib

/-
  Every U with 65536 ≤ U ≤ 65685 satisfies oeis-a237819.R1.H2.R2.H2.
  The leftover is every U > 65685.
-/

namespace OMA.R_oeis_a237819_R1_H2_R2_H2_R1

private theorem exists_65536 : ∃ p : ℕ, p.Prime ∧ p ≤ 65536 ∧ (65536 - p) ^ 40 ≤ 65536 ^ 21 :=
  ⟨65521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65537 : ∃ p : ℕ, p.Prime ∧ p ≤ 65537 ∧ (65537 - p) ^ 40 ≤ 65537 ^ 21 :=
  ⟨65537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65538 : ∃ p : ℕ, p.Prime ∧ p ≤ 65538 ∧ (65538 - p) ^ 40 ≤ 65538 ^ 21 :=
  ⟨65537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65539 : ∃ p : ℕ, p.Prime ∧ p ≤ 65539 ∧ (65539 - p) ^ 40 ≤ 65539 ^ 21 :=
  ⟨65539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65540 : ∃ p : ℕ, p.Prime ∧ p ≤ 65540 ∧ (65540 - p) ^ 40 ≤ 65540 ^ 21 :=
  ⟨65539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65541 : ∃ p : ℕ, p.Prime ∧ p ≤ 65541 ∧ (65541 - p) ^ 40 ≤ 65541 ^ 21 :=
  ⟨65539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65542 : ∃ p : ℕ, p.Prime ∧ p ≤ 65542 ∧ (65542 - p) ^ 40 ≤ 65542 ^ 21 :=
  ⟨65539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65543 : ∃ p : ℕ, p.Prime ∧ p ≤ 65543 ∧ (65543 - p) ^ 40 ≤ 65543 ^ 21 :=
  ⟨65543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65544 : ∃ p : ℕ, p.Prime ∧ p ≤ 65544 ∧ (65544 - p) ^ 40 ≤ 65544 ^ 21 :=
  ⟨65543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65545 : ∃ p : ℕ, p.Prime ∧ p ≤ 65545 ∧ (65545 - p) ^ 40 ≤ 65545 ^ 21 :=
  ⟨65543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65546 : ∃ p : ℕ, p.Prime ∧ p ≤ 65546 ∧ (65546 - p) ^ 40 ≤ 65546 ^ 21 :=
  ⟨65543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65547 : ∃ p : ℕ, p.Prime ∧ p ≤ 65547 ∧ (65547 - p) ^ 40 ≤ 65547 ^ 21 :=
  ⟨65543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65548 : ∃ p : ℕ, p.Prime ∧ p ≤ 65548 ∧ (65548 - p) ^ 40 ≤ 65548 ^ 21 :=
  ⟨65543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65549 : ∃ p : ℕ, p.Prime ∧ p ≤ 65549 ∧ (65549 - p) ^ 40 ≤ 65549 ^ 21 :=
  ⟨65543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65550 : ∃ p : ℕ, p.Prime ∧ p ≤ 65550 ∧ (65550 - p) ^ 40 ≤ 65550 ^ 21 :=
  ⟨65543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65551 : ∃ p : ℕ, p.Prime ∧ p ≤ 65551 ∧ (65551 - p) ^ 40 ≤ 65551 ^ 21 :=
  ⟨65551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65552 : ∃ p : ℕ, p.Prime ∧ p ≤ 65552 ∧ (65552 - p) ^ 40 ≤ 65552 ^ 21 :=
  ⟨65551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65553 : ∃ p : ℕ, p.Prime ∧ p ≤ 65553 ∧ (65553 - p) ^ 40 ≤ 65553 ^ 21 :=
  ⟨65551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65554 : ∃ p : ℕ, p.Prime ∧ p ≤ 65554 ∧ (65554 - p) ^ 40 ≤ 65554 ^ 21 :=
  ⟨65551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65555 : ∃ p : ℕ, p.Prime ∧ p ≤ 65555 ∧ (65555 - p) ^ 40 ≤ 65555 ^ 21 :=
  ⟨65551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65556 : ∃ p : ℕ, p.Prime ∧ p ≤ 65556 ∧ (65556 - p) ^ 40 ≤ 65556 ^ 21 :=
  ⟨65551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65557 : ∃ p : ℕ, p.Prime ∧ p ≤ 65557 ∧ (65557 - p) ^ 40 ≤ 65557 ^ 21 :=
  ⟨65557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65558 : ∃ p : ℕ, p.Prime ∧ p ≤ 65558 ∧ (65558 - p) ^ 40 ≤ 65558 ^ 21 :=
  ⟨65557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65559 : ∃ p : ℕ, p.Prime ∧ p ≤ 65559 ∧ (65559 - p) ^ 40 ≤ 65559 ^ 21 :=
  ⟨65557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65560 : ∃ p : ℕ, p.Prime ∧ p ≤ 65560 ∧ (65560 - p) ^ 40 ≤ 65560 ^ 21 :=
  ⟨65557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65561 : ∃ p : ℕ, p.Prime ∧ p ≤ 65561 ∧ (65561 - p) ^ 40 ≤ 65561 ^ 21 :=
  ⟨65557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65562 : ∃ p : ℕ, p.Prime ∧ p ≤ 65562 ∧ (65562 - p) ^ 40 ≤ 65562 ^ 21 :=
  ⟨65557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65563 : ∃ p : ℕ, p.Prime ∧ p ≤ 65563 ∧ (65563 - p) ^ 40 ≤ 65563 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65564 : ∃ p : ℕ, p.Prime ∧ p ≤ 65564 ∧ (65564 - p) ^ 40 ≤ 65564 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65565 : ∃ p : ℕ, p.Prime ∧ p ≤ 65565 ∧ (65565 - p) ^ 40 ≤ 65565 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65566 : ∃ p : ℕ, p.Prime ∧ p ≤ 65566 ∧ (65566 - p) ^ 40 ≤ 65566 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65567 : ∃ p : ℕ, p.Prime ∧ p ≤ 65567 ∧ (65567 - p) ^ 40 ≤ 65567 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65568 : ∃ p : ℕ, p.Prime ∧ p ≤ 65568 ∧ (65568 - p) ^ 40 ≤ 65568 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65569 : ∃ p : ℕ, p.Prime ∧ p ≤ 65569 ∧ (65569 - p) ^ 40 ≤ 65569 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65570 : ∃ p : ℕ, p.Prime ∧ p ≤ 65570 ∧ (65570 - p) ^ 40 ≤ 65570 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65571 : ∃ p : ℕ, p.Prime ∧ p ≤ 65571 ∧ (65571 - p) ^ 40 ≤ 65571 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65572 : ∃ p : ℕ, p.Prime ∧ p ≤ 65572 ∧ (65572 - p) ^ 40 ≤ 65572 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65573 : ∃ p : ℕ, p.Prime ∧ p ≤ 65573 ∧ (65573 - p) ^ 40 ≤ 65573 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65574 : ∃ p : ℕ, p.Prime ∧ p ≤ 65574 ∧ (65574 - p) ^ 40 ≤ 65574 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65575 : ∃ p : ℕ, p.Prime ∧ p ≤ 65575 ∧ (65575 - p) ^ 40 ≤ 65575 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65576 : ∃ p : ℕ, p.Prime ∧ p ≤ 65576 ∧ (65576 - p) ^ 40 ≤ 65576 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65577 : ∃ p : ℕ, p.Prime ∧ p ≤ 65577 ∧ (65577 - p) ^ 40 ≤ 65577 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65578 : ∃ p : ℕ, p.Prime ∧ p ≤ 65578 ∧ (65578 - p) ^ 40 ≤ 65578 ^ 21 :=
  ⟨65563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65579 : ∃ p : ℕ, p.Prime ∧ p ≤ 65579 ∧ (65579 - p) ^ 40 ≤ 65579 ^ 21 :=
  ⟨65579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65580 : ∃ p : ℕ, p.Prime ∧ p ≤ 65580 ∧ (65580 - p) ^ 40 ≤ 65580 ^ 21 :=
  ⟨65579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65581 : ∃ p : ℕ, p.Prime ∧ p ≤ 65581 ∧ (65581 - p) ^ 40 ≤ 65581 ^ 21 :=
  ⟨65581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65582 : ∃ p : ℕ, p.Prime ∧ p ≤ 65582 ∧ (65582 - p) ^ 40 ≤ 65582 ^ 21 :=
  ⟨65581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65583 : ∃ p : ℕ, p.Prime ∧ p ≤ 65583 ∧ (65583 - p) ^ 40 ≤ 65583 ^ 21 :=
  ⟨65581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65584 : ∃ p : ℕ, p.Prime ∧ p ≤ 65584 ∧ (65584 - p) ^ 40 ≤ 65584 ^ 21 :=
  ⟨65581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65585 : ∃ p : ℕ, p.Prime ∧ p ≤ 65585 ∧ (65585 - p) ^ 40 ≤ 65585 ^ 21 :=
  ⟨65581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65586 : ∃ p : ℕ, p.Prime ∧ p ≤ 65586 ∧ (65586 - p) ^ 40 ≤ 65586 ^ 21 :=
  ⟨65581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65587 : ∃ p : ℕ, p.Prime ∧ p ≤ 65587 ∧ (65587 - p) ^ 40 ≤ 65587 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65588 : ∃ p : ℕ, p.Prime ∧ p ≤ 65588 ∧ (65588 - p) ^ 40 ≤ 65588 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65589 : ∃ p : ℕ, p.Prime ∧ p ≤ 65589 ∧ (65589 - p) ^ 40 ≤ 65589 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65590 : ∃ p : ℕ, p.Prime ∧ p ≤ 65590 ∧ (65590 - p) ^ 40 ≤ 65590 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65591 : ∃ p : ℕ, p.Prime ∧ p ≤ 65591 ∧ (65591 - p) ^ 40 ≤ 65591 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65592 : ∃ p : ℕ, p.Prime ∧ p ≤ 65592 ∧ (65592 - p) ^ 40 ≤ 65592 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65593 : ∃ p : ℕ, p.Prime ∧ p ≤ 65593 ∧ (65593 - p) ^ 40 ≤ 65593 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65594 : ∃ p : ℕ, p.Prime ∧ p ≤ 65594 ∧ (65594 - p) ^ 40 ≤ 65594 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65595 : ∃ p : ℕ, p.Prime ∧ p ≤ 65595 ∧ (65595 - p) ^ 40 ≤ 65595 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65596 : ∃ p : ℕ, p.Prime ∧ p ≤ 65596 ∧ (65596 - p) ^ 40 ≤ 65596 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65597 : ∃ p : ℕ, p.Prime ∧ p ≤ 65597 ∧ (65597 - p) ^ 40 ≤ 65597 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65598 : ∃ p : ℕ, p.Prime ∧ p ≤ 65598 ∧ (65598 - p) ^ 40 ≤ 65598 ^ 21 :=
  ⟨65587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65599 : ∃ p : ℕ, p.Prime ∧ p ≤ 65599 ∧ (65599 - p) ^ 40 ≤ 65599 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65600 : ∃ p : ℕ, p.Prime ∧ p ≤ 65600 ∧ (65600 - p) ^ 40 ≤ 65600 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65601 : ∃ p : ℕ, p.Prime ∧ p ≤ 65601 ∧ (65601 - p) ^ 40 ≤ 65601 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65602 : ∃ p : ℕ, p.Prime ∧ p ≤ 65602 ∧ (65602 - p) ^ 40 ≤ 65602 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65603 : ∃ p : ℕ, p.Prime ∧ p ≤ 65603 ∧ (65603 - p) ^ 40 ≤ 65603 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65604 : ∃ p : ℕ, p.Prime ∧ p ≤ 65604 ∧ (65604 - p) ^ 40 ≤ 65604 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65605 : ∃ p : ℕ, p.Prime ∧ p ≤ 65605 ∧ (65605 - p) ^ 40 ≤ 65605 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65606 : ∃ p : ℕ, p.Prime ∧ p ≤ 65606 ∧ (65606 - p) ^ 40 ≤ 65606 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65607 : ∃ p : ℕ, p.Prime ∧ p ≤ 65607 ∧ (65607 - p) ^ 40 ≤ 65607 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65608 : ∃ p : ℕ, p.Prime ∧ p ≤ 65608 ∧ (65608 - p) ^ 40 ≤ 65608 ^ 21 :=
  ⟨65599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65609 : ∃ p : ℕ, p.Prime ∧ p ≤ 65609 ∧ (65609 - p) ^ 40 ≤ 65609 ^ 21 :=
  ⟨65609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65610 : ∃ p : ℕ, p.Prime ∧ p ≤ 65610 ∧ (65610 - p) ^ 40 ≤ 65610 ^ 21 :=
  ⟨65609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65611 : ∃ p : ℕ, p.Prime ∧ p ≤ 65611 ∧ (65611 - p) ^ 40 ≤ 65611 ^ 21 :=
  ⟨65609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65612 : ∃ p : ℕ, p.Prime ∧ p ≤ 65612 ∧ (65612 - p) ^ 40 ≤ 65612 ^ 21 :=
  ⟨65609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65613 : ∃ p : ℕ, p.Prime ∧ p ≤ 65613 ∧ (65613 - p) ^ 40 ≤ 65613 ^ 21 :=
  ⟨65609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65614 : ∃ p : ℕ, p.Prime ∧ p ≤ 65614 ∧ (65614 - p) ^ 40 ≤ 65614 ^ 21 :=
  ⟨65609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65615 : ∃ p : ℕ, p.Prime ∧ p ≤ 65615 ∧ (65615 - p) ^ 40 ≤ 65615 ^ 21 :=
  ⟨65609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65616 : ∃ p : ℕ, p.Prime ∧ p ≤ 65616 ∧ (65616 - p) ^ 40 ≤ 65616 ^ 21 :=
  ⟨65609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65617 : ∃ p : ℕ, p.Prime ∧ p ≤ 65617 ∧ (65617 - p) ^ 40 ≤ 65617 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65618 : ∃ p : ℕ, p.Prime ∧ p ≤ 65618 ∧ (65618 - p) ^ 40 ≤ 65618 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65619 : ∃ p : ℕ, p.Prime ∧ p ≤ 65619 ∧ (65619 - p) ^ 40 ≤ 65619 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65620 : ∃ p : ℕ, p.Prime ∧ p ≤ 65620 ∧ (65620 - p) ^ 40 ≤ 65620 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65621 : ∃ p : ℕ, p.Prime ∧ p ≤ 65621 ∧ (65621 - p) ^ 40 ≤ 65621 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65622 : ∃ p : ℕ, p.Prime ∧ p ≤ 65622 ∧ (65622 - p) ^ 40 ≤ 65622 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65623 : ∃ p : ℕ, p.Prime ∧ p ≤ 65623 ∧ (65623 - p) ^ 40 ≤ 65623 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65624 : ∃ p : ℕ, p.Prime ∧ p ≤ 65624 ∧ (65624 - p) ^ 40 ≤ 65624 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65625 : ∃ p : ℕ, p.Prime ∧ p ≤ 65625 ∧ (65625 - p) ^ 40 ≤ 65625 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65626 : ∃ p : ℕ, p.Prime ∧ p ≤ 65626 ∧ (65626 - p) ^ 40 ≤ 65626 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65627 : ∃ p : ℕ, p.Prime ∧ p ≤ 65627 ∧ (65627 - p) ^ 40 ≤ 65627 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65628 : ∃ p : ℕ, p.Prime ∧ p ≤ 65628 ∧ (65628 - p) ^ 40 ≤ 65628 ^ 21 :=
  ⟨65617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65629 : ∃ p : ℕ, p.Prime ∧ p ≤ 65629 ∧ (65629 - p) ^ 40 ≤ 65629 ^ 21 :=
  ⟨65629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65630 : ∃ p : ℕ, p.Prime ∧ p ≤ 65630 ∧ (65630 - p) ^ 40 ≤ 65630 ^ 21 :=
  ⟨65629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65631 : ∃ p : ℕ, p.Prime ∧ p ≤ 65631 ∧ (65631 - p) ^ 40 ≤ 65631 ^ 21 :=
  ⟨65629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65632 : ∃ p : ℕ, p.Prime ∧ p ≤ 65632 ∧ (65632 - p) ^ 40 ≤ 65632 ^ 21 :=
  ⟨65629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65633 : ∃ p : ℕ, p.Prime ∧ p ≤ 65633 ∧ (65633 - p) ^ 40 ≤ 65633 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65634 : ∃ p : ℕ, p.Prime ∧ p ≤ 65634 ∧ (65634 - p) ^ 40 ≤ 65634 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65635 : ∃ p : ℕ, p.Prime ∧ p ≤ 65635 ∧ (65635 - p) ^ 40 ≤ 65635 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65636 : ∃ p : ℕ, p.Prime ∧ p ≤ 65636 ∧ (65636 - p) ^ 40 ≤ 65636 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65637 : ∃ p : ℕ, p.Prime ∧ p ≤ 65637 ∧ (65637 - p) ^ 40 ≤ 65637 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65638 : ∃ p : ℕ, p.Prime ∧ p ≤ 65638 ∧ (65638 - p) ^ 40 ≤ 65638 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65639 : ∃ p : ℕ, p.Prime ∧ p ≤ 65639 ∧ (65639 - p) ^ 40 ≤ 65639 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65640 : ∃ p : ℕ, p.Prime ∧ p ≤ 65640 ∧ (65640 - p) ^ 40 ≤ 65640 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65641 : ∃ p : ℕ, p.Prime ∧ p ≤ 65641 ∧ (65641 - p) ^ 40 ≤ 65641 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65642 : ∃ p : ℕ, p.Prime ∧ p ≤ 65642 ∧ (65642 - p) ^ 40 ≤ 65642 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65643 : ∃ p : ℕ, p.Prime ∧ p ≤ 65643 ∧ (65643 - p) ^ 40 ≤ 65643 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65644 : ∃ p : ℕ, p.Prime ∧ p ≤ 65644 ∧ (65644 - p) ^ 40 ≤ 65644 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65645 : ∃ p : ℕ, p.Prime ∧ p ≤ 65645 ∧ (65645 - p) ^ 40 ≤ 65645 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65646 : ∃ p : ℕ, p.Prime ∧ p ≤ 65646 ∧ (65646 - p) ^ 40 ≤ 65646 ^ 21 :=
  ⟨65633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65647 : ∃ p : ℕ, p.Prime ∧ p ≤ 65647 ∧ (65647 - p) ^ 40 ≤ 65647 ^ 21 :=
  ⟨65647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65648 : ∃ p : ℕ, p.Prime ∧ p ≤ 65648 ∧ (65648 - p) ^ 40 ≤ 65648 ^ 21 :=
  ⟨65647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65649 : ∃ p : ℕ, p.Prime ∧ p ≤ 65649 ∧ (65649 - p) ^ 40 ≤ 65649 ^ 21 :=
  ⟨65647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65650 : ∃ p : ℕ, p.Prime ∧ p ≤ 65650 ∧ (65650 - p) ^ 40 ≤ 65650 ^ 21 :=
  ⟨65647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65651 : ∃ p : ℕ, p.Prime ∧ p ≤ 65651 ∧ (65651 - p) ^ 40 ≤ 65651 ^ 21 :=
  ⟨65651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65652 : ∃ p : ℕ, p.Prime ∧ p ≤ 65652 ∧ (65652 - p) ^ 40 ≤ 65652 ^ 21 :=
  ⟨65651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65653 : ∃ p : ℕ, p.Prime ∧ p ≤ 65653 ∧ (65653 - p) ^ 40 ≤ 65653 ^ 21 :=
  ⟨65651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65654 : ∃ p : ℕ, p.Prime ∧ p ≤ 65654 ∧ (65654 - p) ^ 40 ≤ 65654 ^ 21 :=
  ⟨65651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65655 : ∃ p : ℕ, p.Prime ∧ p ≤ 65655 ∧ (65655 - p) ^ 40 ≤ 65655 ^ 21 :=
  ⟨65651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65656 : ∃ p : ℕ, p.Prime ∧ p ≤ 65656 ∧ (65656 - p) ^ 40 ≤ 65656 ^ 21 :=
  ⟨65651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65657 : ∃ p : ℕ, p.Prime ∧ p ≤ 65657 ∧ (65657 - p) ^ 40 ≤ 65657 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65658 : ∃ p : ℕ, p.Prime ∧ p ≤ 65658 ∧ (65658 - p) ^ 40 ≤ 65658 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65659 : ∃ p : ℕ, p.Prime ∧ p ≤ 65659 ∧ (65659 - p) ^ 40 ≤ 65659 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65660 : ∃ p : ℕ, p.Prime ∧ p ≤ 65660 ∧ (65660 - p) ^ 40 ≤ 65660 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65661 : ∃ p : ℕ, p.Prime ∧ p ≤ 65661 ∧ (65661 - p) ^ 40 ≤ 65661 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65662 : ∃ p : ℕ, p.Prime ∧ p ≤ 65662 ∧ (65662 - p) ^ 40 ≤ 65662 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65663 : ∃ p : ℕ, p.Prime ∧ p ≤ 65663 ∧ (65663 - p) ^ 40 ≤ 65663 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65664 : ∃ p : ℕ, p.Prime ∧ p ≤ 65664 ∧ (65664 - p) ^ 40 ≤ 65664 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65665 : ∃ p : ℕ, p.Prime ∧ p ≤ 65665 ∧ (65665 - p) ^ 40 ≤ 65665 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65666 : ∃ p : ℕ, p.Prime ∧ p ≤ 65666 ∧ (65666 - p) ^ 40 ≤ 65666 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65667 : ∃ p : ℕ, p.Prime ∧ p ≤ 65667 ∧ (65667 - p) ^ 40 ≤ 65667 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65668 : ∃ p : ℕ, p.Prime ∧ p ≤ 65668 ∧ (65668 - p) ^ 40 ≤ 65668 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65669 : ∃ p : ℕ, p.Prime ∧ p ≤ 65669 ∧ (65669 - p) ^ 40 ≤ 65669 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65670 : ∃ p : ℕ, p.Prime ∧ p ≤ 65670 ∧ (65670 - p) ^ 40 ≤ 65670 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65671 : ∃ p : ℕ, p.Prime ∧ p ≤ 65671 ∧ (65671 - p) ^ 40 ≤ 65671 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65672 : ∃ p : ℕ, p.Prime ∧ p ≤ 65672 ∧ (65672 - p) ^ 40 ≤ 65672 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65673 : ∃ p : ℕ, p.Prime ∧ p ≤ 65673 ∧ (65673 - p) ^ 40 ≤ 65673 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65674 : ∃ p : ℕ, p.Prime ∧ p ≤ 65674 ∧ (65674 - p) ^ 40 ≤ 65674 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65675 : ∃ p : ℕ, p.Prime ∧ p ≤ 65675 ∧ (65675 - p) ^ 40 ≤ 65675 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65676 : ∃ p : ℕ, p.Prime ∧ p ≤ 65676 ∧ (65676 - p) ^ 40 ≤ 65676 ^ 21 :=
  ⟨65657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65677 : ∃ p : ℕ, p.Prime ∧ p ≤ 65677 ∧ (65677 - p) ^ 40 ≤ 65677 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65678 : ∃ p : ℕ, p.Prime ∧ p ≤ 65678 ∧ (65678 - p) ^ 40 ≤ 65678 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65679 : ∃ p : ℕ, p.Prime ∧ p ≤ 65679 ∧ (65679 - p) ^ 40 ≤ 65679 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65680 : ∃ p : ℕ, p.Prime ∧ p ≤ 65680 ∧ (65680 - p) ^ 40 ≤ 65680 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65681 : ∃ p : ℕ, p.Prime ∧ p ≤ 65681 ∧ (65681 - p) ^ 40 ≤ 65681 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65682 : ∃ p : ℕ, p.Prime ∧ p ≤ 65682 ∧ (65682 - p) ^ 40 ≤ 65682 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65683 : ∃ p : ℕ, p.Prime ∧ p ≤ 65683 ∧ (65683 - p) ^ 40 ≤ 65683 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65684 : ∃ p : ℕ, p.Prime ∧ p ≤ 65684 ∧ (65684 - p) ^ 40 ≤ 65684 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65685 : ∃ p : ℕ, p.Prime ∧ p ≤ 65685 ∧ (65685 - p) ^ 40 ≤ 65685 ^ 21 :=
  ⟨65677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_65536_65555 (U : ℕ) (hlo : 65536 ≤ U) (hhi : U ≤ 65555) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  interval_cases U
  · exact exists_65536
  · exact exists_65537
  · exact exists_65538
  · exact exists_65539
  · exact exists_65540
  · exact exists_65541
  · exact exists_65542
  · exact exists_65543
  · exact exists_65544
  · exact exists_65545
  · exact exists_65546
  · exact exists_65547
  · exact exists_65548
  · exact exists_65549
  · exact exists_65550
  · exact exists_65551
  · exact exists_65552
  · exact exists_65553
  · exact exists_65554
  · exact exists_65555
private theorem exists_block_65556_65575 (U : ℕ) (hlo : 65556 ≤ U) (hhi : U ≤ 65575) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  interval_cases U
  · exact exists_65556
  · exact exists_65557
  · exact exists_65558
  · exact exists_65559
  · exact exists_65560
  · exact exists_65561
  · exact exists_65562
  · exact exists_65563
  · exact exists_65564
  · exact exists_65565
  · exact exists_65566
  · exact exists_65567
  · exact exists_65568
  · exact exists_65569
  · exact exists_65570
  · exact exists_65571
  · exact exists_65572
  · exact exists_65573
  · exact exists_65574
  · exact exists_65575
private theorem exists_block_65576_65595 (U : ℕ) (hlo : 65576 ≤ U) (hhi : U ≤ 65595) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  interval_cases U
  · exact exists_65576
  · exact exists_65577
  · exact exists_65578
  · exact exists_65579
  · exact exists_65580
  · exact exists_65581
  · exact exists_65582
  · exact exists_65583
  · exact exists_65584
  · exact exists_65585
  · exact exists_65586
  · exact exists_65587
  · exact exists_65588
  · exact exists_65589
  · exact exists_65590
  · exact exists_65591
  · exact exists_65592
  · exact exists_65593
  · exact exists_65594
  · exact exists_65595
private theorem exists_block_65596_65615 (U : ℕ) (hlo : 65596 ≤ U) (hhi : U ≤ 65615) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  interval_cases U
  · exact exists_65596
  · exact exists_65597
  · exact exists_65598
  · exact exists_65599
  · exact exists_65600
  · exact exists_65601
  · exact exists_65602
  · exact exists_65603
  · exact exists_65604
  · exact exists_65605
  · exact exists_65606
  · exact exists_65607
  · exact exists_65608
  · exact exists_65609
  · exact exists_65610
  · exact exists_65611
  · exact exists_65612
  · exact exists_65613
  · exact exists_65614
  · exact exists_65615
private theorem exists_block_65616_65635 (U : ℕ) (hlo : 65616 ≤ U) (hhi : U ≤ 65635) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  interval_cases U
  · exact exists_65616
  · exact exists_65617
  · exact exists_65618
  · exact exists_65619
  · exact exists_65620
  · exact exists_65621
  · exact exists_65622
  · exact exists_65623
  · exact exists_65624
  · exact exists_65625
  · exact exists_65626
  · exact exists_65627
  · exact exists_65628
  · exact exists_65629
  · exact exists_65630
  · exact exists_65631
  · exact exists_65632
  · exact exists_65633
  · exact exists_65634
  · exact exists_65635
private theorem exists_block_65636_65655 (U : ℕ) (hlo : 65636 ≤ U) (hhi : U ≤ 65655) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  interval_cases U
  · exact exists_65636
  · exact exists_65637
  · exact exists_65638
  · exact exists_65639
  · exact exists_65640
  · exact exists_65641
  · exact exists_65642
  · exact exists_65643
  · exact exists_65644
  · exact exists_65645
  · exact exists_65646
  · exact exists_65647
  · exact exists_65648
  · exact exists_65649
  · exact exists_65650
  · exact exists_65651
  · exact exists_65652
  · exact exists_65653
  · exact exists_65654
  · exact exists_65655
private theorem exists_block_65656_65675 (U : ℕ) (hlo : 65656 ≤ U) (hhi : U ≤ 65675) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  interval_cases U
  · exact exists_65656
  · exact exists_65657
  · exact exists_65658
  · exact exists_65659
  · exact exists_65660
  · exact exists_65661
  · exact exists_65662
  · exact exists_65663
  · exact exists_65664
  · exact exists_65665
  · exact exists_65666
  · exact exists_65667
  · exact exists_65668
  · exact exists_65669
  · exact exists_65670
  · exact exists_65671
  · exact exists_65672
  · exact exists_65673
  · exact exists_65674
  · exact exists_65675
private theorem exists_block_65676_65685 (U : ℕ) (hlo : 65676 ≤ U) (hhi : U ≤ 65685) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  interval_cases U
  · exact exists_65676
  · exact exists_65677
  · exact exists_65678
  · exact exists_65679
  · exact exists_65680
  · exact exists_65681
  · exact exists_65682
  · exact exists_65683
  · exact exists_65684
  · exact exists_65685

private theorem exists_of_range (U : ℕ) (hn : 65535 < U) (hN : U ≤ 65685) :
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21 := by
  rcases Nat.lt_or_ge U 65556 with h65556 | h65556
  · exact exists_block_65536_65555 U (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h65556)
  rcases Nat.lt_or_ge U 65576 with h65576 | h65576
  · exact exists_block_65556_65575 U h65556 (Nat.lt_succ_iff.mp h65576)
  rcases Nat.lt_or_ge U 65596 with h65596 | h65596
  · exact exists_block_65576_65595 U h65576 (Nat.lt_succ_iff.mp h65596)
  rcases Nat.lt_or_ge U 65616 with h65616 | h65616
  · exact exists_block_65596_65615 U h65596 (Nat.lt_succ_iff.mp h65616)
  rcases Nat.lt_or_ge U 65636 with h65636 | h65636
  · exact exists_block_65616_65635 U h65616 (Nat.lt_succ_iff.mp h65636)
  rcases Nat.lt_or_ge U 65656 with h65656 | h65656
  · exact exists_block_65636_65655 U h65636 (Nat.lt_succ_iff.mp h65656)
  rcases Nat.lt_or_ge U 65676 with h65676 | h65676
  · exact exists_block_65656_65675 U h65656 (Nat.lt_succ_iff.mp h65676)
  exact exists_block_65676_65685 U h65676 hN

def H1 : Prop :=
  ∀ U : ℕ, 65536 ≤ U → U ≤ 65685 → ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21

def H2 : Prop :=
  ∀ U : ℕ, 65685 < U → ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21

theorem H1_holds : H1 := by
  intro U hU hN
  exact exists_of_range U (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R2.H2 := by
  intro h1 h2 U hU
  rcases Nat.lt_or_ge 65685 U with h | h
  · exact h2 U h
  · exact h1 U hU h

end OMA.R_oeis_a237819_R1_H2_R2_H2_R1
