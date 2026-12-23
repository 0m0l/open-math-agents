import OMAReductions.R_mse_1854187_R1_H2_R1
import Mathlib

/-
  Every x with 57500 < x ≤ 57650: there is m with 2x + 1 + 2m and 2x + 1 + 4m prime.
  The leftover is every x > 57650.
-/

namespace OMA.R_mse_1854187_R1_H2_R1_H4_R1

private theorem exists_57501 : ∃ m : ℕ, (2 * 57501 + 1 + 2 * m).Prime ∧ (2 * 57501 + 1 + 4 * m).Prime :=
  ⟨75, by norm_num, by norm_num⟩
private theorem exists_57502 : ∃ m : ℕ, (2 * 57502 + 1 + 2 * m).Prime ∧ (2 * 57502 + 1 + 4 * m).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_57503 : ∃ m : ℕ, (2 * 57503 + 1 + 2 * m).Prime ∧ (2 * 57503 + 1 + 4 * m).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_57504 : ∃ m : ℕ, (2 * 57504 + 1 + 2 * m).Prime ∧ (2 * 57504 + 1 + 4 * m).Prime :=
  ⟨57, by norm_num, by norm_num⟩
private theorem exists_57505 : ∃ m : ℕ, (2 * 57505 + 1 + 2 * m).Prime ∧ (2 * 57505 + 1 + 4 * m).Prime :=
  ⟨28, by norm_num, by norm_num⟩
private theorem exists_57506 : ∃ m : ℕ, (2 * 57506 + 1 + 2 * m).Prime ∧ (2 * 57506 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57507 : ∃ m : ℕ, (2 * 57507 + 1 + 2 * m).Prime ∧ (2 * 57507 + 1 + 4 * m).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_57508 : ∃ m : ℕ, (2 * 57508 + 1 + 2 * m).Prime ∧ (2 * 57508 + 1 + 4 * m).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_57509 : ∃ m : ℕ, (2 * 57509 + 1 + 2 * m).Prime ∧ (2 * 57509 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57510 : ∃ m : ℕ, (2 * 57510 + 1 + 2 * m).Prime ∧ (2 * 57510 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57511 : ∃ m : ℕ, (2 * 57511 + 1 + 2 * m).Prime ∧ (2 * 57511 + 1 + 4 * m).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_57512 : ∃ m : ℕ, (2 * 57512 + 1 + 2 * m).Prime ∧ (2 * 57512 + 1 + 4 * m).Prime :=
  ⟨27, by norm_num, by norm_num⟩
private theorem exists_57513 : ∃ m : ℕ, (2 * 57513 + 1 + 2 * m).Prime ∧ (2 * 57513 + 1 + 4 * m).Prime :=
  ⟨63, by norm_num, by norm_num⟩
private theorem exists_57514 : ∃ m : ℕ, (2 * 57514 + 1 + 2 * m).Prime ∧ (2 * 57514 + 1 + 4 * m).Prime :=
  ⟨52, by norm_num, by norm_num⟩
private theorem exists_57515 : ∃ m : ℕ, (2 * 57515 + 1 + 2 * m).Prime ∧ (2 * 57515 + 1 + 4 * m).Prime :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_57516 : ∃ m : ℕ, (2 * 57516 + 1 + 2 * m).Prime ∧ (2 * 57516 + 1 + 4 * m).Prime :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_57517 : ∃ m : ℕ, (2 * 57517 + 1 + 2 * m).Prime ∧ (2 * 57517 + 1 + 4 * m).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_57518 : ∃ m : ℕ, (2 * 57518 + 1 + 2 * m).Prime ∧ (2 * 57518 + 1 + 4 * m).Prime :=
  ⟨141, by norm_num, by norm_num⟩
private theorem exists_57519 : ∃ m : ℕ, (2 * 57519 + 1 + 2 * m).Prime ∧ (2 * 57519 + 1 + 4 * m).Prime :=
  ⟨72, by norm_num, by norm_num⟩
private theorem exists_57520 : ∃ m : ℕ, (2 * 57520 + 1 + 2 * m).Prime ∧ (2 * 57520 + 1 + 4 * m).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_57521 : ∃ m : ℕ, (2 * 57521 + 1 + 2 * m).Prime ∧ (2 * 57521 + 1 + 4 * m).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_57522 : ∃ m : ℕ, (2 * 57522 + 1 + 2 * m).Prime ∧ (2 * 57522 + 1 + 4 * m).Prime :=
  ⟨27, by norm_num, by norm_num⟩
private theorem exists_57523 : ∃ m : ℕ, (2 * 57523 + 1 + 2 * m).Prime ∧ (2 * 57523 + 1 + 4 * m).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_57524 : ∃ m : ℕ, (2 * 57524 + 1 + 2 * m).Prime ∧ (2 * 57524 + 1 + 4 * m).Prime :=
  ⟨105, by norm_num, by norm_num⟩
private theorem exists_57525 : ∃ m : ℕ, (2 * 57525 + 1 + 2 * m).Prime ∧ (2 * 57525 + 1 + 4 * m).Prime :=
  ⟨33, by norm_num, by norm_num⟩
private theorem exists_57526 : ∃ m : ℕ, (2 * 57526 + 1 + 2 * m).Prime ∧ (2 * 57526 + 1 + 4 * m).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_57527 : ∃ m : ℕ, (2 * 57527 + 1 + 2 * m).Prime ∧ (2 * 57527 + 1 + 4 * m).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_57528 : ∃ m : ℕ, (2 * 57528 + 1 + 2 * m).Prime ∧ (2 * 57528 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57529 : ∃ m : ℕ, (2 * 57529 + 1 + 2 * m).Prime ∧ (2 * 57529 + 1 + 4 * m).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_57530 : ∃ m : ℕ, (2 * 57530 + 1 + 2 * m).Prime ∧ (2 * 57530 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57531 : ∃ m : ℕ, (2 * 57531 + 1 + 2 * m).Prime ∧ (2 * 57531 + 1 + 4 * m).Prime :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_57532 : ∃ m : ℕ, (2 * 57532 + 1 + 2 * m).Prime ∧ (2 * 57532 + 1 + 4 * m).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_57533 : ∃ m : ℕ, (2 * 57533 + 1 + 2 * m).Prime ∧ (2 * 57533 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57534 : ∃ m : ℕ, (2 * 57534 + 1 + 2 * m).Prime ∧ (2 * 57534 + 1 + 4 * m).Prime :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_57535 : ∃ m : ℕ, (2 * 57535 + 1 + 2 * m).Prime ∧ (2 * 57535 + 1 + 4 * m).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_57536 : ∃ m : ℕ, (2 * 57536 + 1 + 2 * m).Prime ∧ (2 * 57536 + 1 + 4 * m).Prime :=
  ⟨129, by norm_num, by norm_num⟩
private theorem exists_57537 : ∃ m : ℕ, (2 * 57537 + 1 + 2 * m).Prime ∧ (2 * 57537 + 1 + 4 * m).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_57538 : ∃ m : ℕ, (2 * 57538 + 1 + 2 * m).Prime ∧ (2 * 57538 + 1 + 4 * m).Prime :=
  ⟨43, by norm_num, by norm_num⟩
private theorem exists_57539 : ∃ m : ℕ, (2 * 57539 + 1 + 2 * m).Prime ∧ (2 * 57539 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57540 : ∃ m : ℕ, (2 * 57540 + 1 + 2 * m).Prime ∧ (2 * 57540 + 1 + 4 * m).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_57541 : ∃ m : ℕ, (2 * 57541 + 1 + 2 * m).Prime ∧ (2 * 57541 + 1 + 4 * m).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_57542 : ∃ m : ℕ, (2 * 57542 + 1 + 2 * m).Prime ∧ (2 * 57542 + 1 + 4 * m).Prime :=
  ⟨63, by norm_num, by norm_num⟩
private theorem exists_57543 : ∃ m : ℕ, (2 * 57543 + 1 + 2 * m).Prime ∧ (2 * 57543 + 1 + 4 * m).Prime :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_57544 : ∃ m : ℕ, (2 * 57544 + 1 + 2 * m).Prime ∧ (2 * 57544 + 1 + 4 * m).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_57545 : ∃ m : ℕ, (2 * 57545 + 1 + 2 * m).Prime ∧ (2 * 57545 + 1 + 4 * m).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_57546 : ∃ m : ℕ, (2 * 57546 + 1 + 2 * m).Prime ∧ (2 * 57546 + 1 + 4 * m).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_57547 : ∃ m : ℕ, (2 * 57547 + 1 + 2 * m).Prime ∧ (2 * 57547 + 1 + 4 * m).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_57548 : ∃ m : ℕ, (2 * 57548 + 1 + 2 * m).Prime ∧ (2 * 57548 + 1 + 4 * m).Prime :=
  ⟨81, by norm_num, by norm_num⟩
private theorem exists_57549 : ∃ m : ℕ, (2 * 57549 + 1 + 2 * m).Prime ∧ (2 * 57549 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57550 : ∃ m : ℕ, (2 * 57550 + 1 + 2 * m).Prime ∧ (2 * 57550 + 1 + 4 * m).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_57551 : ∃ m : ℕ, (2 * 57551 + 1 + 2 * m).Prime ∧ (2 * 57551 + 1 + 4 * m).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_57552 : ∃ m : ℕ, (2 * 57552 + 1 + 2 * m).Prime ∧ (2 * 57552 + 1 + 4 * m).Prime :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_57553 : ∃ m : ℕ, (2 * 57553 + 1 + 2 * m).Prime ∧ (2 * 57553 + 1 + 4 * m).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_57554 : ∃ m : ℕ, (2 * 57554 + 1 + 2 * m).Prime ∧ (2 * 57554 + 1 + 4 * m).Prime :=
  ⟨57, by norm_num, by norm_num⟩
private theorem exists_57555 : ∃ m : ℕ, (2 * 57555 + 1 + 2 * m).Prime ∧ (2 * 57555 + 1 + 4 * m).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_57556 : ∃ m : ℕ, (2 * 57556 + 1 + 2 * m).Prime ∧ (2 * 57556 + 1 + 4 * m).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_57557 : ∃ m : ℕ, (2 * 57557 + 1 + 2 * m).Prime ∧ (2 * 57557 + 1 + 4 * m).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_57558 : ∃ m : ℕ, (2 * 57558 + 1 + 2 * m).Prime ∧ (2 * 57558 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57559 : ∃ m : ℕ, (2 * 57559 + 1 + 2 * m).Prime ∧ (2 * 57559 + 1 + 4 * m).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_57560 : ∃ m : ℕ, (2 * 57560 + 1 + 2 * m).Prime ∧ (2 * 57560 + 1 + 4 * m).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_57561 : ∃ m : ℕ, (2 * 57561 + 1 + 2 * m).Prime ∧ (2 * 57561 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57562 : ∃ m : ℕ, (2 * 57562 + 1 + 2 * m).Prime ∧ (2 * 57562 + 1 + 4 * m).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_57563 : ∃ m : ℕ, (2 * 57563 + 1 + 2 * m).Prime ∧ (2 * 57563 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57564 : ∃ m : ℕ, (2 * 57564 + 1 + 2 * m).Prime ∧ (2 * 57564 + 1 + 4 * m).Prime :=
  ⟨27, by norm_num, by norm_num⟩
private theorem exists_57565 : ∃ m : ℕ, (2 * 57565 + 1 + 2 * m).Prime ∧ (2 * 57565 + 1 + 4 * m).Prime :=
  ⟨53, by norm_num, by norm_num⟩
private theorem exists_57566 : ∃ m : ℕ, (2 * 57566 + 1 + 2 * m).Prime ∧ (2 * 57566 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57567 : ∃ m : ℕ, (2 * 57567 + 1 + 2 * m).Prime ∧ (2 * 57567 + 1 + 4 * m).Prime :=
  ⟨57, by norm_num, by norm_num⟩
private theorem exists_57568 : ∃ m : ℕ, (2 * 57568 + 1 + 2 * m).Prime ∧ (2 * 57568 + 1 + 4 * m).Prime :=
  ⟨43, by norm_num, by norm_num⟩
private theorem exists_57569 : ∃ m : ℕ, (2 * 57569 + 1 + 2 * m).Prime ∧ (2 * 57569 + 1 + 4 * m).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_57570 : ∃ m : ℕ, (2 * 57570 + 1 + 2 * m).Prime ∧ (2 * 57570 + 1 + 4 * m).Prime :=
  ⟨93, by norm_num, by norm_num⟩
private theorem exists_57571 : ∃ m : ℕ, (2 * 57571 + 1 + 2 * m).Prime ∧ (2 * 57571 + 1 + 4 * m).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_57572 : ∃ m : ℕ, (2 * 57572 + 1 + 2 * m).Prime ∧ (2 * 57572 + 1 + 4 * m).Prime :=
  ⟨39, by norm_num, by norm_num⟩
private theorem exists_57573 : ∃ m : ℕ, (2 * 57573 + 1 + 2 * m).Prime ∧ (2 * 57573 + 1 + 4 * m).Prime :=
  ⟨45, by norm_num, by norm_num⟩
private theorem exists_57574 : ∃ m : ℕ, (2 * 57574 + 1 + 2 * m).Prime ∧ (2 * 57574 + 1 + 4 * m).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_57575 : ∃ m : ℕ, (2 * 57575 + 1 + 2 * m).Prime ∧ (2 * 57575 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57576 : ∃ m : ℕ, (2 * 57576 + 1 + 2 * m).Prime ∧ (2 * 57576 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57577 : ∃ m : ℕ, (2 * 57577 + 1 + 2 * m).Prime ∧ (2 * 57577 + 1 + 4 * m).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_57578 : ∃ m : ℕ, (2 * 57578 + 1 + 2 * m).Prime ∧ (2 * 57578 + 1 + 4 * m).Prime :=
  ⟨51, by norm_num, by norm_num⟩
private theorem exists_57579 : ∃ m : ℕ, (2 * 57579 + 1 + 2 * m).Prime ∧ (2 * 57579 + 1 + 4 * m).Prime :=
  ⟨60, by norm_num, by norm_num⟩
private theorem exists_57580 : ∃ m : ℕ, (2 * 57580 + 1 + 2 * m).Prime ∧ (2 * 57580 + 1 + 4 * m).Prime :=
  ⟨44, by norm_num, by norm_num⟩
private theorem exists_57581 : ∃ m : ℕ, (2 * 57581 + 1 + 2 * m).Prime ∧ (2 * 57581 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57582 : ∃ m : ℕ, (2 * 57582 + 1 + 2 * m).Prime ∧ (2 * 57582 + 1 + 4 * m).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_57583 : ∃ m : ℕ, (2 * 57583 + 1 + 2 * m).Prime ∧ (2 * 57583 + 1 + 4 * m).Prime :=
  ⟨28, by norm_num, by norm_num⟩
private theorem exists_57584 : ∃ m : ℕ, (2 * 57584 + 1 + 2 * m).Prime ∧ (2 * 57584 + 1 + 4 * m).Prime :=
  ⟨75, by norm_num, by norm_num⟩
private theorem exists_57585 : ∃ m : ℕ, (2 * 57585 + 1 + 2 * m).Prime ∧ (2 * 57585 + 1 + 4 * m).Prime :=
  ⟨33, by norm_num, by norm_num⟩
private theorem exists_57586 : ∃ m : ℕ, (2 * 57586 + 1 + 2 * m).Prime ∧ (2 * 57586 + 1 + 4 * m).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_57587 : ∃ m : ℕ, (2 * 57587 + 1 + 2 * m).Prime ∧ (2 * 57587 + 1 + 4 * m).Prime :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_57588 : ∃ m : ℕ, (2 * 57588 + 1 + 2 * m).Prime ∧ (2 * 57588 + 1 + 4 * m).Prime :=
  ⟨36, by norm_num, by norm_num⟩
private theorem exists_57589 : ∃ m : ℕ, (2 * 57589 + 1 + 2 * m).Prime ∧ (2 * 57589 + 1 + 4 * m).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_57590 : ∃ m : ℕ, (2 * 57590 + 1 + 2 * m).Prime ∧ (2 * 57590 + 1 + 4 * m).Prime :=
  ⟨39, by norm_num, by norm_num⟩
private theorem exists_57591 : ∃ m : ℕ, (2 * 57591 + 1 + 2 * m).Prime ∧ (2 * 57591 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57592 : ∃ m : ℕ, (2 * 57592 + 1 + 2 * m).Prime ∧ (2 * 57592 + 1 + 4 * m).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_57593 : ∃ m : ℕ, (2 * 57593 + 1 + 2 * m).Prime ∧ (2 * 57593 + 1 + 4 * m).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_57594 : ∃ m : ℕ, (2 * 57594 + 1 + 2 * m).Prime ∧ (2 * 57594 + 1 + 4 * m).Prime :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_57595 : ∃ m : ℕ, (2 * 57595 + 1 + 2 * m).Prime ∧ (2 * 57595 + 1 + 4 * m).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_57596 : ∃ m : ℕ, (2 * 57596 + 1 + 2 * m).Prime ∧ (2 * 57596 + 1 + 4 * m).Prime :=
  ⟨69, by norm_num, by norm_num⟩
private theorem exists_57597 : ∃ m : ℕ, (2 * 57597 + 1 + 2 * m).Prime ∧ (2 * 57597 + 1 + 4 * m).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_57598 : ∃ m : ℕ, (2 * 57598 + 1 + 2 * m).Prime ∧ (2 * 57598 + 1 + 4 * m).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_57599 : ∃ m : ℕ, (2 * 57599 + 1 + 2 * m).Prime ∧ (2 * 57599 + 1 + 4 * m).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_57600 : ∃ m : ℕ, (2 * 57600 + 1 + 2 * m).Prime ∧ (2 * 57600 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57601 : ∃ m : ℕ, (2 * 57601 + 1 + 2 * m).Prime ∧ (2 * 57601 + 1 + 4 * m).Prime :=
  ⟨49, by norm_num, by norm_num⟩
private theorem exists_57602 : ∃ m : ℕ, (2 * 57602 + 1 + 2 * m).Prime ∧ (2 * 57602 + 1 + 4 * m).Prime :=
  ⟨66, by norm_num, by norm_num⟩
private theorem exists_57603 : ∃ m : ℕ, (2 * 57603 + 1 + 2 * m).Prime ∧ (2 * 57603 + 1 + 4 * m).Prime :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_57604 : ∃ m : ℕ, (2 * 57604 + 1 + 2 * m).Prime ∧ (2 * 57604 + 1 + 4 * m).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_57605 : ∃ m : ℕ, (2 * 57605 + 1 + 2 * m).Prime ∧ (2 * 57605 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57606 : ∃ m : ℕ, (2 * 57606 + 1 + 2 * m).Prime ∧ (2 * 57606 + 1 + 4 * m).Prime :=
  ⟨54, by norm_num, by norm_num⟩
private theorem exists_57607 : ∃ m : ℕ, (2 * 57607 + 1 + 2 * m).Prime ∧ (2 * 57607 + 1 + 4 * m).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_57608 : ∃ m : ℕ, (2 * 57608 + 1 + 2 * m).Prime ∧ (2 * 57608 + 1 + 4 * m).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_57609 : ∃ m : ℕ, (2 * 57609 + 1 + 2 * m).Prime ∧ (2 * 57609 + 1 + 4 * m).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_57610 : ∃ m : ℕ, (2 * 57610 + 1 + 2 * m).Prime ∧ (2 * 57610 + 1 + 4 * m).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_57611 : ∃ m : ℕ, (2 * 57611 + 1 + 2 * m).Prime ∧ (2 * 57611 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57612 : ∃ m : ℕ, (2 * 57612 + 1 + 2 * m).Prime ∧ (2 * 57612 + 1 + 4 * m).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_57613 : ∃ m : ℕ, (2 * 57613 + 1 + 2 * m).Prime ∧ (2 * 57613 + 1 + 4 * m).Prime :=
  ⟨26, by norm_num, by norm_num⟩
private theorem exists_57614 : ∃ m : ℕ, (2 * 57614 + 1 + 2 * m).Prime ∧ (2 * 57614 + 1 + 4 * m).Prime :=
  ⟨96, by norm_num, by norm_num⟩
private theorem exists_57615 : ∃ m : ℕ, (2 * 57615 + 1 + 2 * m).Prime ∧ (2 * 57615 + 1 + 4 * m).Prime :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_57616 : ∃ m : ℕ, (2 * 57616 + 1 + 2 * m).Prime ∧ (2 * 57616 + 1 + 4 * m).Prime :=
  ⟨47, by norm_num, by norm_num⟩
private theorem exists_57617 : ∃ m : ℕ, (2 * 57617 + 1 + 2 * m).Prime ∧ (2 * 57617 + 1 + 4 * m).Prime :=
  ⟨132, by norm_num, by norm_num⟩
private theorem exists_57618 : ∃ m : ℕ, (2 * 57618 + 1 + 2 * m).Prime ∧ (2 * 57618 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57619 : ∃ m : ℕ, (2 * 57619 + 1 + 2 * m).Prime ∧ (2 * 57619 + 1 + 4 * m).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_57620 : ∃ m : ℕ, (2 * 57620 + 1 + 2 * m).Prime ∧ (2 * 57620 + 1 + 4 * m).Prime :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_57621 : ∃ m : ℕ, (2 * 57621 + 1 + 2 * m).Prime ∧ (2 * 57621 + 1 + 4 * m).Prime :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_57622 : ∃ m : ℕ, (2 * 57622 + 1 + 2 * m).Prime ∧ (2 * 57622 + 1 + 4 * m).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_57623 : ∃ m : ℕ, (2 * 57623 + 1 + 2 * m).Prime ∧ (2 * 57623 + 1 + 4 * m).Prime :=
  ⟨126, by norm_num, by norm_num⟩
private theorem exists_57624 : ∃ m : ℕ, (2 * 57624 + 1 + 2 * m).Prime ∧ (2 * 57624 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57625 : ∃ m : ℕ, (2 * 57625 + 1 + 2 * m).Prime ∧ (2 * 57625 + 1 + 4 * m).Prime :=
  ⟨55, by norm_num, by norm_num⟩
private theorem exists_57626 : ∃ m : ℕ, (2 * 57626 + 1 + 2 * m).Prime ∧ (2 * 57626 + 1 + 4 * m).Prime :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_57627 : ∃ m : ℕ, (2 * 57627 + 1 + 2 * m).Prime ∧ (2 * 57627 + 1 + 4 * m).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_57628 : ∃ m : ℕ, (2 * 57628 + 1 + 2 * m).Prime ∧ (2 * 57628 + 1 + 4 * m).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_57629 : ∃ m : ℕ, (2 * 57629 + 1 + 2 * m).Prime ∧ (2 * 57629 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57630 : ∃ m : ℕ, (2 * 57630 + 1 + 2 * m).Prime ∧ (2 * 57630 + 1 + 4 * m).Prime :=
  ⟨84, by norm_num, by norm_num⟩
private theorem exists_57631 : ∃ m : ℕ, (2 * 57631 + 1 + 2 * m).Prime ∧ (2 * 57631 + 1 + 4 * m).Prime :=
  ⟨20, by norm_num, by norm_num⟩
private theorem exists_57632 : ∃ m : ℕ, (2 * 57632 + 1 + 2 * m).Prime ∧ (2 * 57632 + 1 + 4 * m).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_57633 : ∃ m : ℕ, (2 * 57633 + 1 + 2 * m).Prime ∧ (2 * 57633 + 1 + 4 * m).Prime :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_57634 : ∃ m : ℕ, (2 * 57634 + 1 + 2 * m).Prime ∧ (2 * 57634 + 1 + 4 * m).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_57635 : ∃ m : ℕ, (2 * 57635 + 1 + 2 * m).Prime ∧ (2 * 57635 + 1 + 4 * m).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_57636 : ∃ m : ℕ, (2 * 57636 + 1 + 2 * m).Prime ∧ (2 * 57636 + 1 + 4 * m).Prime :=
  ⟨144, by norm_num, by norm_num⟩
private theorem exists_57637 : ∃ m : ℕ, (2 * 57637 + 1 + 2 * m).Prime ∧ (2 * 57637 + 1 + 4 * m).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_57638 : ∃ m : ℕ, (2 * 57638 + 1 + 2 * m).Prime ∧ (2 * 57638 + 1 + 4 * m).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_57639 : ∃ m : ℕ, (2 * 57639 + 1 + 2 * m).Prime ∧ (2 * 57639 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_57640 : ∃ m : ℕ, (2 * 57640 + 1 + 2 * m).Prime ∧ (2 * 57640 + 1 + 4 * m).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_57641 : ∃ m : ℕ, (2 * 57641 + 1 + 2 * m).Prime ∧ (2 * 57641 + 1 + 4 * m).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_57642 : ∃ m : ℕ, (2 * 57642 + 1 + 2 * m).Prime ∧ (2 * 57642 + 1 + 4 * m).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_57643 : ∃ m : ℕ, (2 * 57643 + 1 + 2 * m).Prime ∧ (2 * 57643 + 1 + 4 * m).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_57644 : ∃ m : ℕ, (2 * 57644 + 1 + 2 * m).Prime ∧ (2 * 57644 + 1 + 4 * m).Prime :=
  ⟨66, by norm_num, by norm_num⟩
private theorem exists_57645 : ∃ m : ℕ, (2 * 57645 + 1 + 2 * m).Prime ∧ (2 * 57645 + 1 + 4 * m).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_57646 : ∃ m : ℕ, (2 * 57646 + 1 + 2 * m).Prime ∧ (2 * 57646 + 1 + 4 * m).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_57647 : ∃ m : ℕ, (2 * 57647 + 1 + 2 * m).Prime ∧ (2 * 57647 + 1 + 4 * m).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_57648 : ∃ m : ℕ, (2 * 57648 + 1 + 2 * m).Prime ∧ (2 * 57648 + 1 + 4 * m).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_57649 : ∃ m : ℕ, (2 * 57649 + 1 + 2 * m).Prime ∧ (2 * 57649 + 1 + 4 * m).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_57650 : ∃ m : ℕ, (2 * 57650 + 1 + 2 * m).Prime ∧ (2 * 57650 + 1 + 4 * m).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_block_57501_57520 (x : ℕ) (hlo : 57501 ≤ x) (hhi : x ≤ 57520) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  interval_cases x
  · exact exists_57501
  · exact exists_57502
  · exact exists_57503
  · exact exists_57504
  · exact exists_57505
  · exact exists_57506
  · exact exists_57507
  · exact exists_57508
  · exact exists_57509
  · exact exists_57510
  · exact exists_57511
  · exact exists_57512
  · exact exists_57513
  · exact exists_57514
  · exact exists_57515
  · exact exists_57516
  · exact exists_57517
  · exact exists_57518
  · exact exists_57519
  · exact exists_57520
private theorem exists_block_57521_57540 (x : ℕ) (hlo : 57521 ≤ x) (hhi : x ≤ 57540) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  interval_cases x
  · exact exists_57521
  · exact exists_57522
  · exact exists_57523
  · exact exists_57524
  · exact exists_57525
  · exact exists_57526
  · exact exists_57527
  · exact exists_57528
  · exact exists_57529
  · exact exists_57530
  · exact exists_57531
  · exact exists_57532
  · exact exists_57533
  · exact exists_57534
  · exact exists_57535
  · exact exists_57536
  · exact exists_57537
  · exact exists_57538
  · exact exists_57539
  · exact exists_57540
private theorem exists_block_57541_57560 (x : ℕ) (hlo : 57541 ≤ x) (hhi : x ≤ 57560) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  interval_cases x
  · exact exists_57541
  · exact exists_57542
  · exact exists_57543
  · exact exists_57544
  · exact exists_57545
  · exact exists_57546
  · exact exists_57547
  · exact exists_57548
  · exact exists_57549
  · exact exists_57550
  · exact exists_57551
  · exact exists_57552
  · exact exists_57553
  · exact exists_57554
  · exact exists_57555
  · exact exists_57556
  · exact exists_57557
  · exact exists_57558
  · exact exists_57559
  · exact exists_57560
private theorem exists_block_57561_57580 (x : ℕ) (hlo : 57561 ≤ x) (hhi : x ≤ 57580) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  interval_cases x
  · exact exists_57561
  · exact exists_57562
  · exact exists_57563
  · exact exists_57564
  · exact exists_57565
  · exact exists_57566
  · exact exists_57567
  · exact exists_57568
  · exact exists_57569
  · exact exists_57570
  · exact exists_57571
  · exact exists_57572
  · exact exists_57573
  · exact exists_57574
  · exact exists_57575
  · exact exists_57576
  · exact exists_57577
  · exact exists_57578
  · exact exists_57579
  · exact exists_57580
private theorem exists_block_57581_57600 (x : ℕ) (hlo : 57581 ≤ x) (hhi : x ≤ 57600) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  interval_cases x
  · exact exists_57581
  · exact exists_57582
  · exact exists_57583
  · exact exists_57584
  · exact exists_57585
  · exact exists_57586
  · exact exists_57587
  · exact exists_57588
  · exact exists_57589
  · exact exists_57590
  · exact exists_57591
  · exact exists_57592
  · exact exists_57593
  · exact exists_57594
  · exact exists_57595
  · exact exists_57596
  · exact exists_57597
  · exact exists_57598
  · exact exists_57599
  · exact exists_57600
private theorem exists_block_57601_57620 (x : ℕ) (hlo : 57601 ≤ x) (hhi : x ≤ 57620) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  interval_cases x
  · exact exists_57601
  · exact exists_57602
  · exact exists_57603
  · exact exists_57604
  · exact exists_57605
  · exact exists_57606
  · exact exists_57607
  · exact exists_57608
  · exact exists_57609
  · exact exists_57610
  · exact exists_57611
  · exact exists_57612
  · exact exists_57613
  · exact exists_57614
  · exact exists_57615
  · exact exists_57616
  · exact exists_57617
  · exact exists_57618
  · exact exists_57619
  · exact exists_57620
private theorem exists_block_57621_57640 (x : ℕ) (hlo : 57621 ≤ x) (hhi : x ≤ 57640) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  interval_cases x
  · exact exists_57621
  · exact exists_57622
  · exact exists_57623
  · exact exists_57624
  · exact exists_57625
  · exact exists_57626
  · exact exists_57627
  · exact exists_57628
  · exact exists_57629
  · exact exists_57630
  · exact exists_57631
  · exact exists_57632
  · exact exists_57633
  · exact exists_57634
  · exact exists_57635
  · exact exists_57636
  · exact exists_57637
  · exact exists_57638
  · exact exists_57639
  · exact exists_57640
private theorem exists_block_57641_57650 (x : ℕ) (hlo : 57641 ≤ x) (hhi : x ≤ 57650) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  interval_cases x
  · exact exists_57641
  · exact exists_57642
  · exact exists_57643
  · exact exists_57644
  · exact exists_57645
  · exact exists_57646
  · exact exists_57647
  · exact exists_57648
  · exact exists_57649
  · exact exists_57650

private theorem exists_of_range (x : ℕ) (hn : 57500 < x) (hN : x ≤ 57650) :
    ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime := by
  rcases Nat.lt_or_ge x 57521 with h57521 | h57521
  · exact exists_block_57501_57520 x (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h57521)
  rcases Nat.lt_or_ge x 57541 with h57541 | h57541
  · exact exists_block_57521_57540 x h57521 (Nat.lt_succ_iff.mp h57541)
  rcases Nat.lt_or_ge x 57561 with h57561 | h57561
  · exact exists_block_57541_57560 x h57541 (Nat.lt_succ_iff.mp h57561)
  rcases Nat.lt_or_ge x 57581 with h57581 | h57581
  · exact exists_block_57561_57580 x h57561 (Nat.lt_succ_iff.mp h57581)
  rcases Nat.lt_or_ge x 57601 with h57601 | h57601
  · exact exists_block_57581_57600 x h57581 (Nat.lt_succ_iff.mp h57601)
  rcases Nat.lt_or_ge x 57621 with h57621 | h57621
  · exact exists_block_57601_57620 x h57601 (Nat.lt_succ_iff.mp h57621)
  rcases Nat.lt_or_ge x 57641 with h57641 | h57641
  · exact exists_block_57621_57640 x h57621 (Nat.lt_succ_iff.mp h57641)
  exact exists_block_57641_57650 x h57641 hN

def H1 : Prop :=
  ∀ x : ℕ, 57500 < x → x ≤ 57650 → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

def H2 : Prop :=
  ∀ x : ℕ, 57650 < x → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

theorem H1_holds : H1 := by
  intro x hn hN
  exact exists_of_range x hn hN

theorem main : H1 → H2 → OMA.R_mse_1854187_R1_H2_R1.H4 := by
  intro h1 h2 x hl
  rcases Nat.lt_or_ge 57650 x with h | h
  · exact h2 x h
  · exact h1 x hl h

end OMA.R_mse_1854187_R1_H2_R1_H4_R1
