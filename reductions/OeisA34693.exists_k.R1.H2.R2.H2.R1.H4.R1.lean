import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1
import Mathlib

/-
  Every m with 3500 < m ≤ 3650: there is k < 4m with 4mk + 1 prime.
  The leftover is every m > 3650.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1

private theorem exists_3501 : ∃ k < 4 * 3501, (4 * 3501 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3502 : ∃ k < 4 * 3502, (4 * 3502 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3503 : ∃ k < 4 * 3503, (4 * 3503 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3504 : ∃ k < 4 * 3504, (4 * 3504 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_3505 : ∃ k < 4 * 3505, (4 * 3505 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3506 : ∃ k < 4 * 3506, (4 * 3506 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3507 : ∃ k < 4 * 3507, (4 * 3507 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3508 : ∃ k < 4 * 3508, (4 * 3508 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3509 : ∃ k < 4 * 3509, (4 * 3509 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3510 : ∃ k < 4 * 3510, (4 * 3510 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3511 : ∃ k < 4 * 3511, (4 * 3511 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_3512 : ∃ k < 4 * 3512, (4 * 3512 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3513 : ∃ k < 4 * 3513, (4 * 3513 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3514 : ∃ k < 4 * 3514, (4 * 3514 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3515 : ∃ k < 4 * 3515, (4 * 3515 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3516 : ∃ k < 4 * 3516, (4 * 3516 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3517 : ∃ k < 4 * 3517, (4 * 3517 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_3518 : ∃ k < 4 * 3518, (4 * 3518 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_3519 : ∃ k < 4 * 3519, (4 * 3519 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3520 : ∃ k < 4 * 3520, (4 * 3520 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3521 : ∃ k < 4 * 3521, (4 * 3521 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_3522 : ∃ k < 4 * 3522, (4 * 3522 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_3523 : ∃ k < 4 * 3523, (4 * 3523 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3524 : ∃ k < 4 * 3524, (4 * 3524 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3525 : ∃ k < 4 * 3525, (4 * 3525 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3526 : ∃ k < 4 * 3526, (4 * 3526 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3527 : ∃ k < 4 * 3527, (4 * 3527 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3528 : ∃ k < 4 * 3528, (4 * 3528 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3529 : ∃ k < 4 * 3529, (4 * 3529 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3530 : ∃ k < 4 * 3530, (4 * 3530 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_3531 : ∃ k < 4 * 3531, (4 * 3531 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3532 : ∃ k < 4 * 3532, (4 * 3532 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3533 : ∃ k < 4 * 3533, (4 * 3533 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3534 : ∃ k < 4 * 3534, (4 * 3534 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3535 : ∃ k < 4 * 3535, (4 * 3535 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3536 : ∃ k < 4 * 3536, (4 * 3536 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3537 : ∃ k < 4 * 3537, (4 * 3537 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3538 : ∃ k < 4 * 3538, (4 * 3538 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3539 : ∃ k < 4 * 3539, (4 * 3539 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_3540 : ∃ k < 4 * 3540, (4 * 3540 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3541 : ∃ k < 4 * 3541, (4 * 3541 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3542 : ∃ k < 4 * 3542, (4 * 3542 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3543 : ∃ k < 4 * 3543, (4 * 3543 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3544 : ∃ k < 4 * 3544, (4 * 3544 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3545 : ∃ k < 4 * 3545, (4 * 3545 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3546 : ∃ k < 4 * 3546, (4 * 3546 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3547 : ∃ k < 4 * 3547, (4 * 3547 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3548 : ∃ k < 4 * 3548, (4 * 3548 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3549 : ∃ k < 4 * 3549, (4 * 3549 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3550 : ∃ k < 4 * 3550, (4 * 3550 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3551 : ∃ k < 4 * 3551, (4 * 3551 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3552 : ∃ k < 4 * 3552, (4 * 3552 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_3553 : ∃ k < 4 * 3553, (4 * 3553 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_3554 : ∃ k < 4 * 3554, (4 * 3554 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3555 : ∃ k < 4 * 3555, (4 * 3555 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3556 : ∃ k < 4 * 3556, (4 * 3556 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3557 : ∃ k < 4 * 3557, (4 * 3557 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3558 : ∃ k < 4 * 3558, (4 * 3558 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3559 : ∃ k < 4 * 3559, (4 * 3559 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3560 : ∃ k < 4 * 3560, (4 * 3560 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_3561 : ∃ k < 4 * 3561, (4 * 3561 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3562 : ∃ k < 4 * 3562, (4 * 3562 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3563 : ∃ k < 4 * 3563, (4 * 3563 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3564 : ∃ k < 4 * 3564, (4 * 3564 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3565 : ∃ k < 4 * 3565, (4 * 3565 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3566 : ∃ k < 4 * 3566, (4 * 3566 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3567 : ∃ k < 4 * 3567, (4 * 3567 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3568 : ∃ k < 4 * 3568, (4 * 3568 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3569 : ∃ k < 4 * 3569, (4 * 3569 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3570 : ∃ k < 4 * 3570, (4 * 3570 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3571 : ∃ k < 4 * 3571, (4 * 3571 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3572 : ∃ k < 4 * 3572, (4 * 3572 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_3573 : ∃ k < 4 * 3573, (4 * 3573 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3574 : ∃ k < 4 * 3574, (4 * 3574 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_3575 : ∃ k < 4 * 3575, (4 * 3575 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3576 : ∃ k < 4 * 3576, (4 * 3576 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3577 : ∃ k < 4 * 3577, (4 * 3577 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_3578 : ∃ k < 4 * 3578, (4 * 3578 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3579 : ∃ k < 4 * 3579, (4 * 3579 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3580 : ∃ k < 4 * 3580, (4 * 3580 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3581 : ∃ k < 4 * 3581, (4 * 3581 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3582 : ∃ k < 4 * 3582, (4 * 3582 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3583 : ∃ k < 4 * 3583, (4 * 3583 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3584 : ∃ k < 4 * 3584, (4 * 3584 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3585 : ∃ k < 4 * 3585, (4 * 3585 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3586 : ∃ k < 4 * 3586, (4 * 3586 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_3587 : ∃ k < 4 * 3587, (4 * 3587 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3588 : ∃ k < 4 * 3588, (4 * 3588 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3589 : ∃ k < 4 * 3589, (4 * 3589 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3590 : ∃ k < 4 * 3590, (4 * 3590 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3591 : ∃ k < 4 * 3591, (4 * 3591 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3592 : ∃ k < 4 * 3592, (4 * 3592 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3593 : ∃ k < 4 * 3593, (4 * 3593 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3594 : ∃ k < 4 * 3594, (4 * 3594 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3595 : ∃ k < 4 * 3595, (4 * 3595 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_3596 : ∃ k < 4 * 3596, (4 * 3596 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_3597 : ∃ k < 4 * 3597, (4 * 3597 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3598 : ∃ k < 4 * 3598, (4 * 3598 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3599 : ∃ k < 4 * 3599, (4 * 3599 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3600 : ∃ k < 4 * 3600, (4 * 3600 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3601 : ∃ k < 4 * 3601, (4 * 3601 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3602 : ∃ k < 4 * 3602, (4 * 3602 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3603 : ∃ k < 4 * 3603, (4 * 3603 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3604 : ∃ k < 4 * 3604, (4 * 3604 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3605 : ∃ k < 4 * 3605, (4 * 3605 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3606 : ∃ k < 4 * 3606, (4 * 3606 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3607 : ∃ k < 4 * 3607, (4 * 3607 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3608 : ∃ k < 4 * 3608, (4 * 3608 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3609 : ∃ k < 4 * 3609, (4 * 3609 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3610 : ∃ k < 4 * 3610, (4 * 3610 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3611 : ∃ k < 4 * 3611, (4 * 3611 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3612 : ∃ k < 4 * 3612, (4 * 3612 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3613 : ∃ k < 4 * 3613, (4 * 3613 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3614 : ∃ k < 4 * 3614, (4 * 3614 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_3615 : ∃ k < 4 * 3615, (4 * 3615 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3616 : ∃ k < 4 * 3616, (4 * 3616 * k + 1).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_3617 : ∃ k < 4 * 3617, (4 * 3617 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3618 : ∃ k < 4 * 3618, (4 * 3618 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_3619 : ∃ k < 4 * 3619, (4 * 3619 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3620 : ∃ k < 4 * 3620, (4 * 3620 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3621 : ∃ k < 4 * 3621, (4 * 3621 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3622 : ∃ k < 4 * 3622, (4 * 3622 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3623 : ∃ k < 4 * 3623, (4 * 3623 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3624 : ∃ k < 4 * 3624, (4 * 3624 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3625 : ∃ k < 4 * 3625, (4 * 3625 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_3626 : ∃ k < 4 * 3626, (4 * 3626 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3627 : ∃ k < 4 * 3627, (4 * 3627 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3628 : ∃ k < 4 * 3628, (4 * 3628 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3629 : ∃ k < 4 * 3629, (4 * 3629 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3630 : ∃ k < 4 * 3630, (4 * 3630 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3631 : ∃ k < 4 * 3631, (4 * 3631 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3632 : ∃ k < 4 * 3632, (4 * 3632 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_3633 : ∃ k < 4 * 3633, (4 * 3633 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3634 : ∃ k < 4 * 3634, (4 * 3634 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3635 : ∃ k < 4 * 3635, (4 * 3635 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_3636 : ∃ k < 4 * 3636, (4 * 3636 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3637 : ∃ k < 4 * 3637, (4 * 3637 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3638 : ∃ k < 4 * 3638, (4 * 3638 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_3639 : ∃ k < 4 * 3639, (4 * 3639 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3640 : ∃ k < 4 * 3640, (4 * 3640 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3641 : ∃ k < 4 * 3641, (4 * 3641 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3642 : ∃ k < 4 * 3642, (4 * 3642 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3643 : ∃ k < 4 * 3643, (4 * 3643 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3644 : ∃ k < 4 * 3644, (4 * 3644 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_3645 : ∃ k < 4 * 3645, (4 * 3645 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_3646 : ∃ k < 4 * 3646, (4 * 3646 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3647 : ∃ k < 4 * 3647, (4 * 3647 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_3648 : ∃ k < 4 * 3648, (4 * 3648 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3649 : ∃ k < 4 * 3649, (4 * 3649 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_3650 : ∃ k < 4 * 3650, (4 * 3650 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_block_3501_3520 (m : ℕ) (hlo : 3501 ≤ m) (hhi : m ≤ 3520) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_3521_3540 (m : ℕ) (hlo : 3521 ≤ m) (hhi : m ≤ 3540) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_3541_3560 (m : ℕ) (hlo : 3541 ≤ m) (hhi : m ≤ 3560) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_3561_3580 (m : ℕ) (hlo : 3561 ≤ m) (hhi : m ≤ 3580) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_3581_3600 (m : ℕ) (hlo : 3581 ≤ m) (hhi : m ≤ 3600) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_3601_3620 (m : ℕ) (hlo : 3601 ≤ m) (hhi : m ≤ 3620) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_3621_3640 (m : ℕ) (hlo : 3621 ≤ m) (hhi : m ≤ 3640) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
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
private theorem exists_block_3641_3650 (m : ℕ) (hlo : 3641 ≤ m) (hhi : m ≤ 3650) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 3500 < m) (hN : m ≤ 3650) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 3521 with h3521 | h3521
  · exact exists_block_3501_3520 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3521)
  rcases Nat.lt_or_ge m 3541 with h3541 | h3541
  · exact exists_block_3521_3540 m h3521 (Nat.lt_succ_iff.mp h3541)
  rcases Nat.lt_or_ge m 3561 with h3561 | h3561
  · exact exists_block_3541_3560 m h3541 (Nat.lt_succ_iff.mp h3561)
  rcases Nat.lt_or_ge m 3581 with h3581 | h3581
  · exact exists_block_3561_3580 m h3561 (Nat.lt_succ_iff.mp h3581)
  rcases Nat.lt_or_ge m 3601 with h3601 | h3601
  · exact exists_block_3581_3600 m h3581 (Nat.lt_succ_iff.mp h3601)
  rcases Nat.lt_or_ge m 3621 with h3621 | h3621
  · exact exists_block_3601_3620 m h3601 (Nat.lt_succ_iff.mp h3621)
  rcases Nat.lt_or_ge m 3641 with h3641 | h3641
  · exact exists_block_3621_3640 m h3621 (Nat.lt_succ_iff.mp h3641)
  exact exists_block_3641_3650 m h3641 hN

def H1 : Prop :=
  ∀ m : ℕ, 3500 < m → m ≤ 3650 → ∃ k < 4 * m, (4 * m * k + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 3650 < m → ∃ k < 4 * m, (4 * m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1.H4 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 3650 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1
