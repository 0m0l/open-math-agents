import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 3500 < n ≤ 3650 has m ≤ n with n - m and n + m both prime, by explicit witnesses.
  The leftover is every n > 3650.
-/

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3501 : ∃ m : ℕ, m ≤ 3501 ∧ (3501 - m).Prime ∧ (3501 + m).Prime :=
  by exact ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3502 : ∃ m : ℕ, m ≤ 3502 ∧ (3502 - m).Prime ∧ (3502 + m).Prime :=
  by exact ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3503 : ∃ m : ℕ, m ≤ 3503 ∧ (3503 - m).Prime ∧ (3503 + m).Prime :=
  by exact ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3504 : ∃ m : ℕ, m ≤ 3504 ∧ (3504 - m).Prime ∧ (3504 + m).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3505 : ∃ m : ℕ, m ≤ 3505 ∧ (3505 - m).Prime ∧ (3505 + m).Prime :=
  by exact ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3506 : ∃ m : ℕ, m ≤ 3506 ∧ (3506 - m).Prime ∧ (3506 + m).Prime :=
  by exact ⟨117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3507 : ∃ m : ℕ, m ≤ 3507 ∧ (3507 - m).Prime ∧ (3507 + m).Prime :=
  by exact ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3508 : ∃ m : ℕ, m ≤ 3508 ∧ (3508 - m).Prime ∧ (3508 + m).Prime :=
  by exact ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3509 : ∃ m : ℕ, m ≤ 3509 ∧ (3509 - m).Prime ∧ (3509 + m).Prime :=
  by exact ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3510 : ∃ m : ℕ, m ≤ 3510 ∧ (3510 - m).Prime ∧ (3510 + m).Prime :=
  by exact ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3511 : ∃ m : ℕ, m ≤ 3511 ∧ (3511 - m).Prime ∧ (3511 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3512 : ∃ m : ℕ, m ≤ 3512 ∧ (3512 - m).Prime ∧ (3512 + m).Prime :=
  by exact ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3513 : ∃ m : ℕ, m ≤ 3513 ∧ (3513 - m).Prime ∧ (3513 + m).Prime :=
  by exact ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3514 : ∃ m : ℕ, m ≤ 3514 ∧ (3514 - m).Prime ∧ (3514 + m).Prime :=
  by exact ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3515 : ∃ m : ℕ, m ≤ 3515 ∧ (3515 - m).Prime ∧ (3515 + m).Prime :=
  by exact ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3516 : ∃ m : ℕ, m ≤ 3516 ∧ (3516 - m).Prime ∧ (3516 + m).Prime :=
  by exact ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3517 : ∃ m : ℕ, m ≤ 3517 ∧ (3517 - m).Prime ∧ (3517 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3518 : ∃ m : ℕ, m ≤ 3518 ∧ (3518 - m).Prime ∧ (3518 + m).Prime :=
  by exact ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3519 : ∃ m : ℕ, m ≤ 3519 ∧ (3519 - m).Prime ∧ (3519 + m).Prime :=
  by exact ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3520 : ∃ m : ℕ, m ≤ 3520 ∧ (3520 - m).Prime ∧ (3520 + m).Prime :=
  by exact ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3521 : ∃ m : ℕ, m ≤ 3521 ∧ (3521 - m).Prime ∧ (3521 + m).Prime :=
  by exact ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3522 : ∃ m : ℕ, m ≤ 3522 ∧ (3522 - m).Prime ∧ (3522 + m).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3523 : ∃ m : ℕ, m ≤ 3523 ∧ (3523 - m).Prime ∧ (3523 + m).Prime :=
  by exact ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3524 : ∃ m : ℕ, m ≤ 3524 ∧ (3524 - m).Prime ∧ (3524 + m).Prime :=
  by exact ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3525 : ∃ m : ℕ, m ≤ 3525 ∧ (3525 - m).Prime ∧ (3525 + m).Prime :=
  by exact ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3526 : ∃ m : ℕ, m ≤ 3526 ∧ (3526 - m).Prime ∧ (3526 + m).Prime :=
  by exact ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3527 : ∃ m : ℕ, m ≤ 3527 ∧ (3527 - m).Prime ∧ (3527 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3528 : ∃ m : ℕ, m ≤ 3528 ∧ (3528 - m).Prime ∧ (3528 + m).Prime :=
  by exact ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3529 : ∃ m : ℕ, m ≤ 3529 ∧ (3529 - m).Prime ∧ (3529 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3530 : ∃ m : ℕ, m ≤ 3530 ∧ (3530 - m).Prime ∧ (3530 + m).Prime :=
  by exact ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3531 : ∃ m : ℕ, m ≤ 3531 ∧ (3531 - m).Prime ∧ (3531 + m).Prime :=
  by exact ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3532 : ∃ m : ℕ, m ≤ 3532 ∧ (3532 - m).Prime ∧ (3532 + m).Prime :=
  by exact ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3533 : ∃ m : ℕ, m ≤ 3533 ∧ (3533 - m).Prime ∧ (3533 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3534 : ∃ m : ℕ, m ≤ 3534 ∧ (3534 - m).Prime ∧ (3534 + m).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3535 : ∃ m : ℕ, m ≤ 3535 ∧ (3535 - m).Prime ∧ (3535 + m).Prime :=
  by exact ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3536 : ∃ m : ℕ, m ≤ 3536 ∧ (3536 - m).Prime ∧ (3536 + m).Prime :=
  by exact ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3537 : ∃ m : ℕ, m ≤ 3537 ∧ (3537 - m).Prime ∧ (3537 + m).Prime :=
  by exact ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3538 : ∃ m : ℕ, m ≤ 3538 ∧ (3538 - m).Prime ∧ (3538 + m).Prime :=
  by exact ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3539 : ∃ m : ℕ, m ≤ 3539 ∧ (3539 - m).Prime ∧ (3539 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3540 : ∃ m : ℕ, m ≤ 3540 ∧ (3540 - m).Prime ∧ (3540 + m).Prime :=
  by exact ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3541 : ∃ m : ℕ, m ≤ 3541 ∧ (3541 - m).Prime ∧ (3541 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3542 : ∃ m : ℕ, m ≤ 3542 ∧ (3542 - m).Prime ∧ (3542 + m).Prime :=
  by exact ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3543 : ∃ m : ℕ, m ≤ 3543 ∧ (3543 - m).Prime ∧ (3543 + m).Prime :=
  by exact ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3544 : ∃ m : ℕ, m ≤ 3544 ∧ (3544 - m).Prime ∧ (3544 + m).Prime :=
  by exact ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3545 : ∃ m : ℕ, m ≤ 3545 ∧ (3545 - m).Prime ∧ (3545 + m).Prime :=
  by exact ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3546 : ∃ m : ℕ, m ≤ 3546 ∧ (3546 - m).Prime ∧ (3546 + m).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3547 : ∃ m : ℕ, m ≤ 3547 ∧ (3547 - m).Prime ∧ (3547 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3548 : ∃ m : ℕ, m ≤ 3548 ∧ (3548 - m).Prime ∧ (3548 + m).Prime :=
  by exact ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3549 : ∃ m : ℕ, m ≤ 3549 ∧ (3549 - m).Prime ∧ (3549 + m).Prime :=
  by exact ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3550 : ∃ m : ℕ, m ≤ 3550 ∧ (3550 - m).Prime ∧ (3550 + m).Prime :=
  by exact ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3551 : ∃ m : ℕ, m ≤ 3551 ∧ (3551 - m).Prime ∧ (3551 + m).Prime :=
  by exact ⟨228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3552 : ∃ m : ℕ, m ≤ 3552 ∧ (3552 - m).Prime ∧ (3552 + m).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3553 : ∃ m : ℕ, m ≤ 3553 ∧ (3553 - m).Prime ∧ (3553 + m).Prime :=
  by exact ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3554 : ∃ m : ℕ, m ≤ 3554 ∧ (3554 - m).Prime ∧ (3554 + m).Prime :=
  by exact ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3555 : ∃ m : ℕ, m ≤ 3555 ∧ (3555 - m).Prime ∧ (3555 + m).Prime :=
  by exact ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3556 : ∃ m : ℕ, m ≤ 3556 ∧ (3556 - m).Prime ∧ (3556 + m).Prime :=
  by exact ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3557 : ∃ m : ℕ, m ≤ 3557 ∧ (3557 - m).Prime ∧ (3557 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3558 : ∃ m : ℕ, m ≤ 3558 ∧ (3558 - m).Prime ∧ (3558 + m).Prime :=
  by exact ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3559 : ∃ m : ℕ, m ≤ 3559 ∧ (3559 - m).Prime ∧ (3559 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3560 : ∃ m : ℕ, m ≤ 3560 ∧ (3560 - m).Prime ∧ (3560 + m).Prime :=
  by exact ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3561 : ∃ m : ℕ, m ≤ 3561 ∧ (3561 - m).Prime ∧ (3561 + m).Prime :=
  by exact ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3562 : ∃ m : ℕ, m ≤ 3562 ∧ (3562 - m).Prime ∧ (3562 + m).Prime :=
  by exact ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3563 : ∃ m : ℕ, m ≤ 3563 ∧ (3563 - m).Prime ∧ (3563 + m).Prime :=
  by exact ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3564 : ∃ m : ℕ, m ≤ 3564 ∧ (3564 - m).Prime ∧ (3564 + m).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3565 : ∃ m : ℕ, m ≤ 3565 ∧ (3565 - m).Prime ∧ (3565 + m).Prime :=
  by exact ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3566 : ∃ m : ℕ, m ≤ 3566 ∧ (3566 - m).Prime ∧ (3566 + m).Prime :=
  by exact ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3567 : ∃ m : ℕ, m ≤ 3567 ∧ (3567 - m).Prime ∧ (3567 + m).Prime :=
  by exact ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3568 : ∃ m : ℕ, m ≤ 3568 ∧ (3568 - m).Prime ∧ (3568 + m).Prime :=
  by exact ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3569 : ∃ m : ℕ, m ≤ 3569 ∧ (3569 - m).Prime ∧ (3569 + m).Prime :=
  by exact ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3570 : ∃ m : ℕ, m ≤ 3570 ∧ (3570 - m).Prime ∧ (3570 + m).Prime :=
  by exact ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3571 : ∃ m : ℕ, m ≤ 3571 ∧ (3571 - m).Prime ∧ (3571 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3572 : ∃ m : ℕ, m ≤ 3572 ∧ (3572 - m).Prime ∧ (3572 + m).Prime :=
  by exact ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3573 : ∃ m : ℕ, m ≤ 3573 ∧ (3573 - m).Prime ∧ (3573 + m).Prime :=
  by exact ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3574 : ∃ m : ℕ, m ≤ 3574 ∧ (3574 - m).Prime ∧ (3574 + m).Prime :=
  by exact ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3575 : ∃ m : ℕ, m ≤ 3575 ∧ (3575 - m).Prime ∧ (3575 + m).Prime :=
  by exact ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3576 : ∃ m : ℕ, m ≤ 3576 ∧ (3576 - m).Prime ∧ (3576 + m).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3577 : ∃ m : ℕ, m ≤ 3577 ∧ (3577 - m).Prime ∧ (3577 + m).Prime :=
  by exact ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3578 : ∃ m : ℕ, m ≤ 3578 ∧ (3578 - m).Prime ∧ (3578 + m).Prime :=
  by exact ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3579 : ∃ m : ℕ, m ≤ 3579 ∧ (3579 - m).Prime ∧ (3579 + m).Prime :=
  by exact ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3580 : ∃ m : ℕ, m ≤ 3580 ∧ (3580 - m).Prime ∧ (3580 + m).Prime :=
  by exact ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3581 : ∃ m : ℕ, m ≤ 3581 ∧ (3581 - m).Prime ∧ (3581 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3582 : ∃ m : ℕ, m ≤ 3582 ∧ (3582 - m).Prime ∧ (3582 + m).Prime :=
  by exact ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3583 : ∃ m : ℕ, m ≤ 3583 ∧ (3583 - m).Prime ∧ (3583 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3584 : ∃ m : ℕ, m ≤ 3584 ∧ (3584 - m).Prime ∧ (3584 + m).Prime :=
  by exact ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3585 : ∃ m : ℕ, m ≤ 3585 ∧ (3585 - m).Prime ∧ (3585 + m).Prime :=
  by exact ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3586 : ∃ m : ℕ, m ≤ 3586 ∧ (3586 - m).Prime ∧ (3586 + m).Prime :=
  by exact ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3587 : ∃ m : ℕ, m ≤ 3587 ∧ (3587 - m).Prime ∧ (3587 + m).Prime :=
  by exact ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3588 : ∃ m : ℕ, m ≤ 3588 ∧ (3588 - m).Prime ∧ (3588 + m).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3589 : ∃ m : ℕ, m ≤ 3589 ∧ (3589 - m).Prime ∧ (3589 + m).Prime :=
  by exact ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3590 : ∃ m : ℕ, m ≤ 3590 ∧ (3590 - m).Prime ∧ (3590 + m).Prime :=
  by exact ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3591 : ∃ m : ℕ, m ≤ 3591 ∧ (3591 - m).Prime ∧ (3591 + m).Prime :=
  by exact ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3592 : ∃ m : ℕ, m ≤ 3592 ∧ (3592 - m).Prime ∧ (3592 + m).Prime :=
  by exact ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3593 : ∃ m : ℕ, m ≤ 3593 ∧ (3593 - m).Prime ∧ (3593 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3594 : ∃ m : ℕ, m ≤ 3594 ∧ (3594 - m).Prime ∧ (3594 + m).Prime :=
  by exact ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3595 : ∃ m : ℕ, m ≤ 3595 ∧ (3595 - m).Prime ∧ (3595 + m).Prime :=
  by exact ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3596 : ∃ m : ℕ, m ≤ 3596 ∧ (3596 - m).Prime ∧ (3596 + m).Prime :=
  by exact ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3597 : ∃ m : ℕ, m ≤ 3597 ∧ (3597 - m).Prime ∧ (3597 + m).Prime :=
  by exact ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3598 : ∃ m : ℕ, m ≤ 3598 ∧ (3598 - m).Prime ∧ (3598 + m).Prime :=
  by exact ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3599 : ∃ m : ℕ, m ≤ 3599 ∧ (3599 - m).Prime ∧ (3599 + m).Prime :=
  by exact ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3600 : ∃ m : ℕ, m ≤ 3600 ∧ (3600 - m).Prime ∧ (3600 + m).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3601 : ∃ m : ℕ, m ≤ 3601 ∧ (3601 - m).Prime ∧ (3601 + m).Prime :=
  by exact ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3602 : ∃ m : ℕ, m ≤ 3602 ∧ (3602 - m).Prime ∧ (3602 + m).Prime :=
  by exact ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3603 : ∃ m : ℕ, m ≤ 3603 ∧ (3603 - m).Prime ∧ (3603 + m).Prime :=
  by exact ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3604 : ∃ m : ℕ, m ≤ 3604 ∧ (3604 - m).Prime ∧ (3604 + m).Prime :=
  by exact ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3605 : ∃ m : ℕ, m ≤ 3605 ∧ (3605 - m).Prime ∧ (3605 + m).Prime :=
  by exact ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3606 : ∃ m : ℕ, m ≤ 3606 ∧ (3606 - m).Prime ∧ (3606 + m).Prime :=
  by exact ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3607 : ∃ m : ℕ, m ≤ 3607 ∧ (3607 - m).Prime ∧ (3607 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3608 : ∃ m : ℕ, m ≤ 3608 ∧ (3608 - m).Prime ∧ (3608 + m).Prime :=
  by exact ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3609 : ∃ m : ℕ, m ≤ 3609 ∧ (3609 - m).Prime ∧ (3609 + m).Prime :=
  by exact ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3610 : ∃ m : ℕ, m ≤ 3610 ∧ (3610 - m).Prime ∧ (3610 + m).Prime :=
  by exact ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3611 : ∃ m : ℕ, m ≤ 3611 ∧ (3611 - m).Prime ∧ (3611 + m).Prime :=
  by exact ⟨150, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3612 : ∃ m : ℕ, m ≤ 3612 ∧ (3612 - m).Prime ∧ (3612 + m).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3613 : ∃ m : ℕ, m ≤ 3613 ∧ (3613 - m).Prime ∧ (3613 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3614 : ∃ m : ℕ, m ≤ 3614 ∧ (3614 - m).Prime ∧ (3614 + m).Prime :=
  by exact ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3615 : ∃ m : ℕ, m ≤ 3615 ∧ (3615 - m).Prime ∧ (3615 + m).Prime :=
  by exact ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3616 : ∃ m : ℕ, m ≤ 3616 ∧ (3616 - m).Prime ∧ (3616 + m).Prime :=
  by exact ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3617 : ∃ m : ℕ, m ≤ 3617 ∧ (3617 - m).Prime ∧ (3617 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3618 : ∃ m : ℕ, m ≤ 3618 ∧ (3618 - m).Prime ∧ (3618 + m).Prime :=
  by exact ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3619 : ∃ m : ℕ, m ≤ 3619 ∧ (3619 - m).Prime ∧ (3619 + m).Prime :=
  by exact ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3620 : ∃ m : ℕ, m ≤ 3620 ∧ (3620 - m).Prime ∧ (3620 + m).Prime :=
  by exact ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3621 : ∃ m : ℕ, m ≤ 3621 ∧ (3621 - m).Prime ∧ (3621 + m).Prime :=
  by exact ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3622 : ∃ m : ℕ, m ≤ 3622 ∧ (3622 - m).Prime ∧ (3622 + m).Prime :=
  by exact ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3623 : ∃ m : ℕ, m ≤ 3623 ∧ (3623 - m).Prime ∧ (3623 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3624 : ∃ m : ℕ, m ≤ 3624 ∧ (3624 - m).Prime ∧ (3624 + m).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3625 : ∃ m : ℕ, m ≤ 3625 ∧ (3625 - m).Prime ∧ (3625 + m).Prime :=
  by exact ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3626 : ∃ m : ℕ, m ≤ 3626 ∧ (3626 - m).Prime ∧ (3626 + m).Prime :=
  by exact ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3627 : ∃ m : ℕ, m ≤ 3627 ∧ (3627 - m).Prime ∧ (3627 + m).Prime :=
  by exact ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3628 : ∃ m : ℕ, m ≤ 3628 ∧ (3628 - m).Prime ∧ (3628 + m).Prime :=
  by exact ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3629 : ∃ m : ℕ, m ≤ 3629 ∧ (3629 - m).Prime ∧ (3629 + m).Prime :=
  by exact ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3630 : ∃ m : ℕ, m ≤ 3630 ∧ (3630 - m).Prime ∧ (3630 + m).Prime :=
  by exact ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3631 : ∃ m : ℕ, m ≤ 3631 ∧ (3631 - m).Prime ∧ (3631 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3632 : ∃ m : ℕ, m ≤ 3632 ∧ (3632 - m).Prime ∧ (3632 + m).Prime :=
  by exact ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3633 : ∃ m : ℕ, m ≤ 3633 ∧ (3633 - m).Prime ∧ (3633 + m).Prime :=
  by exact ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3634 : ∃ m : ℕ, m ≤ 3634 ∧ (3634 - m).Prime ∧ (3634 + m).Prime :=
  by exact ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3635 : ∃ m : ℕ, m ≤ 3635 ∧ (3635 - m).Prime ∧ (3635 + m).Prime :=
  by exact ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3636 : ∃ m : ℕ, m ≤ 3636 ∧ (3636 - m).Prime ∧ (3636 + m).Prime :=
  by exact ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3637 : ∃ m : ℕ, m ≤ 3637 ∧ (3637 - m).Prime ∧ (3637 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3638 : ∃ m : ℕ, m ≤ 3638 ∧ (3638 - m).Prime ∧ (3638 + m).Prime :=
  by exact ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3639 : ∃ m : ℕ, m ≤ 3639 ∧ (3639 - m).Prime ∧ (3639 + m).Prime :=
  by exact ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3640 : ∃ m : ℕ, m ≤ 3640 ∧ (3640 - m).Prime ∧ (3640 + m).Prime :=
  by exact ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3641 : ∃ m : ℕ, m ≤ 3641 ∧ (3641 - m).Prime ∧ (3641 + m).Prime :=
  by exact ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3642 : ∃ m : ℕ, m ≤ 3642 ∧ (3642 - m).Prime ∧ (3642 + m).Prime :=
  by exact ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3643 : ∃ m : ℕ, m ≤ 3643 ∧ (3643 - m).Prime ∧ (3643 + m).Prime :=
  by exact ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3644 : ∃ m : ℕ, m ≤ 3644 ∧ (3644 - m).Prime ∧ (3644 + m).Prime :=
  by exact ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3645 : ∃ m : ℕ, m ≤ 3645 ∧ (3645 - m).Prime ∧ (3645 + m).Prime :=
  by exact ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3646 : ∃ m : ℕ, m ≤ 3646 ∧ (3646 - m).Prime ∧ (3646 + m).Prime :=
  by exact ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3647 : ∃ m : ℕ, m ≤ 3647 ∧ (3647 - m).Prime ∧ (3647 + m).Prime :=
  by exact ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3648 : ∃ m : ℕ, m ≤ 3648 ∧ (3648 - m).Prime ∧ (3648 + m).Prime :=
  by exact ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3649 : ∃ m : ℕ, m ≤ 3649 ∧ (3649 - m).Prime ∧ (3649 + m).Prime :=
  by exact ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3650 : ∃ m : ℕ, m ≤ 3650 ∧ (3650 - m).Prime ∧ (3650 + m).Prime :=
  by exact ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_3501_3520 (n : ℕ) (hlo : 3501 ≤ n) (hhi : n ≤ 3520) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3501
  · exact exists_3502
  · exact exists_3503
  · exact exists_3504
  · exact exists_3505
  · exact exists_3506
  · exact exists_3507
  · exact exists_3508
  · exact exists_3509
  · exact exists_3510
  · exact exists_3511
  · exact exists_3512
  · exact exists_3513
  · exact exists_3514
  · exact exists_3515
  · exact exists_3516
  · exact exists_3517
  · exact exists_3518
  · exact exists_3519
  · exact exists_3520
private theorem exists_block_3521_3540 (n : ℕ) (hlo : 3521 ≤ n) (hhi : n ≤ 3540) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3521
  · exact exists_3522
  · exact exists_3523
  · exact exists_3524
  · exact exists_3525
  · exact exists_3526
  · exact exists_3527
  · exact exists_3528
  · exact exists_3529
  · exact exists_3530
  · exact exists_3531
  · exact exists_3532
  · exact exists_3533
  · exact exists_3534
  · exact exists_3535
  · exact exists_3536
  · exact exists_3537
  · exact exists_3538
  · exact exists_3539
  · exact exists_3540
private theorem exists_block_3541_3560 (n : ℕ) (hlo : 3541 ≤ n) (hhi : n ≤ 3560) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3541
  · exact exists_3542
  · exact exists_3543
  · exact exists_3544
  · exact exists_3545
  · exact exists_3546
  · exact exists_3547
  · exact exists_3548
  · exact exists_3549
  · exact exists_3550
  · exact exists_3551
  · exact exists_3552
  · exact exists_3553
  · exact exists_3554
  · exact exists_3555
  · exact exists_3556
  · exact exists_3557
  · exact exists_3558
  · exact exists_3559
  · exact exists_3560
private theorem exists_block_3561_3580 (n : ℕ) (hlo : 3561 ≤ n) (hhi : n ≤ 3580) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3561
  · exact exists_3562
  · exact exists_3563
  · exact exists_3564
  · exact exists_3565
  · exact exists_3566
  · exact exists_3567
  · exact exists_3568
  · exact exists_3569
  · exact exists_3570
  · exact exists_3571
  · exact exists_3572
  · exact exists_3573
  · exact exists_3574
  · exact exists_3575
  · exact exists_3576
  · exact exists_3577
  · exact exists_3578
  · exact exists_3579
  · exact exists_3580
private theorem exists_block_3581_3600 (n : ℕ) (hlo : 3581 ≤ n) (hhi : n ≤ 3600) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3581
  · exact exists_3582
  · exact exists_3583
  · exact exists_3584
  · exact exists_3585
  · exact exists_3586
  · exact exists_3587
  · exact exists_3588
  · exact exists_3589
  · exact exists_3590
  · exact exists_3591
  · exact exists_3592
  · exact exists_3593
  · exact exists_3594
  · exact exists_3595
  · exact exists_3596
  · exact exists_3597
  · exact exists_3598
  · exact exists_3599
  · exact exists_3600
private theorem exists_block_3601_3620 (n : ℕ) (hlo : 3601 ≤ n) (hhi : n ≤ 3620) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3601
  · exact exists_3602
  · exact exists_3603
  · exact exists_3604
  · exact exists_3605
  · exact exists_3606
  · exact exists_3607
  · exact exists_3608
  · exact exists_3609
  · exact exists_3610
  · exact exists_3611
  · exact exists_3612
  · exact exists_3613
  · exact exists_3614
  · exact exists_3615
  · exact exists_3616
  · exact exists_3617
  · exact exists_3618
  · exact exists_3619
  · exact exists_3620
private theorem exists_block_3621_3640 (n : ℕ) (hlo : 3621 ≤ n) (hhi : n ≤ 3640) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3621
  · exact exists_3622
  · exact exists_3623
  · exact exists_3624
  · exact exists_3625
  · exact exists_3626
  · exact exists_3627
  · exact exists_3628
  · exact exists_3629
  · exact exists_3630
  · exact exists_3631
  · exact exists_3632
  · exact exists_3633
  · exact exists_3634
  · exact exists_3635
  · exact exists_3636
  · exact exists_3637
  · exact exists_3638
  · exact exists_3639
  · exact exists_3640
private theorem exists_block_3641_3650 (n : ℕ) (hlo : 3641 ≤ n) (hhi : n ≤ 3650) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3641
  · exact exists_3642
  · exact exists_3643
  · exact exists_3644
  · exact exists_3645
  · exact exists_3646
  · exact exists_3647
  · exact exists_3648
  · exact exists_3649
  · exact exists_3650

private theorem exists_of_range (n : ℕ) (hn : 3500 < n) (hN : n ≤ 3650) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 3521 with h3521 | h3521
  · exact exists_block_3501_3520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3521)
  rcases Nat.lt_or_ge n 3541 with h3541 | h3541
  · exact exists_block_3521_3540 n h3521 (Nat.lt_succ_iff.mp h3541)
  rcases Nat.lt_or_ge n 3561 with h3561 | h3561
  · exact exists_block_3541_3560 n h3541 (Nat.lt_succ_iff.mp h3561)
  rcases Nat.lt_or_ge n 3581 with h3581 | h3581
  · exact exists_block_3561_3580 n h3561 (Nat.lt_succ_iff.mp h3581)
  rcases Nat.lt_or_ge n 3601 with h3601 | h3601
  · exact exists_block_3581_3600 n h3581 (Nat.lt_succ_iff.mp h3601)
  rcases Nat.lt_or_ge n 3621 with h3621 | h3621
  · exact exists_block_3601_3620 n h3601 (Nat.lt_succ_iff.mp h3621)
  rcases Nat.lt_or_ge n 3641 with h3641 | h3641
  · exact exists_block_3621_3640 n h3621 (Nat.lt_succ_iff.mp h3641)
  exact exists_block_3641_3650 n h3641 hN

def H1 : Prop :=
  ∀ n : ℕ, 3500 < n → n ≤ 3650 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3650 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3650 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1
