import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1
import Mathlib

/-
  Every n with 4500 < n ≤ 4600 has prime p in (n, 2n) with n^2-n+p and n^2+n-p prime.
  The leftover is every n > 4600.
-/

namespace OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1

private theorem exists_4501 : ∃ p : ℕ, p.Prime ∧ 4501 < p ∧ p < 2 * 4501 ∧ Nat.Prime (4501 ^ 2 - 4501 + p) ∧ Nat.Prime (4501 ^ 2 + 4501 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4502 : ∃ p : ℕ, p.Prime ∧ 4502 < p ∧ p < 2 * 4502 ∧ Nat.Prime (4502 ^ 2 - 4502 + p) ∧ Nat.Prime (4502 ^ 2 + 4502 - p) :=
  ⟨4877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4503 : ∃ p : ℕ, p.Prime ∧ 4503 < p ∧ p < 2 * 4503 ∧ Nat.Prime (4503 ^ 2 - 4503 + p) ∧ Nat.Prime (4503 ^ 2 + 4503 - p) :=
  ⟨4523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4504 : ∃ p : ℕ, p.Prime ∧ 4504 < p ∧ p < 2 * 4504 ∧ Nat.Prime (4504 ^ 2 - 4504 + p) ∧ Nat.Prime (4504 ^ 2 + 4504 - p) :=
  ⟨4801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4505 : ∃ p : ℕ, p.Prime ∧ 4505 < p ∧ p < 2 * 4505 ∧ Nat.Prime (4505 ^ 2 - 4505 + p) ∧ Nat.Prime (4505 ^ 2 + 4505 - p) :=
  ⟨4967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4506 : ∃ p : ℕ, p.Prime ∧ 4506 < p ∧ p < 2 * 4506 ∧ Nat.Prime (4506 ^ 2 - 4506 + p) ∧ Nat.Prime (4506 ^ 2 + 4506 - p) :=
  ⟨4519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4507 : ∃ p : ℕ, p.Prime ∧ 4507 < p ∧ p < 2 * 4507 ∧ Nat.Prime (4507 ^ 2 - 4507 + p) ∧ Nat.Prime (4507 ^ 2 + 4507 - p) :=
  ⟨4969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4508 : ∃ p : ℕ, p.Prime ∧ 4508 < p ∧ p < 2 * 4508 ∧ Nat.Prime (4508 ^ 2 - 4508 + p) ∧ Nat.Prime (4508 ^ 2 + 4508 - p) :=
  ⟨4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4509 : ∃ p : ℕ, p.Prime ∧ 4509 < p ∧ p < 2 * 4509 ∧ Nat.Prime (4509 ^ 2 - 4509 + p) ∧ Nat.Prime (4509 ^ 2 + 4509 - p) :=
  ⟨4567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4510 : ∃ p : ℕ, p.Prime ∧ 4510 < p ∧ p < 2 * 4510 ∧ Nat.Prime (4510 ^ 2 - 4510 + p) ∧ Nat.Prime (4510 ^ 2 + 4510 - p) :=
  ⟨4861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4511 : ∃ p : ℕ, p.Prime ∧ 4511 < p ∧ p < 2 * 4511 ∧ Nat.Prime (4511 ^ 2 - 4511 + p) ∧ Nat.Prime (4511 ^ 2 + 4511 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4512 : ∃ p : ℕ, p.Prime ∧ 4512 < p ∧ p < 2 * 4512 ∧ Nat.Prime (4512 ^ 2 - 4512 + p) ∧ Nat.Prime (4512 ^ 2 + 4512 - p) :=
  ⟨4649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4513 : ∃ p : ℕ, p.Prime ∧ 4513 < p ∧ p < 2 * 4513 ∧ Nat.Prime (4513 ^ 2 - 4513 + p) ∧ Nat.Prime (4513 ^ 2 + 4513 - p) :=
  ⟨4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4514 : ∃ p : ℕ, p.Prime ∧ 4514 < p ∧ p < 2 * 4514 ∧ Nat.Prime (4514 ^ 2 - 4514 + p) ∧ Nat.Prime (4514 ^ 2 + 4514 - p) :=
  ⟨4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4515 : ∃ p : ℕ, p.Prime ∧ 4515 < p ∧ p < 2 * 4515 ∧ Nat.Prime (4515 ^ 2 - 4515 + p) ∧ Nat.Prime (4515 ^ 2 + 4515 - p) :=
  ⟨4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4516 : ∃ p : ℕ, p.Prime ∧ 4516 < p ∧ p < 2 * 4516 ∧ Nat.Prime (4516 ^ 2 - 4516 + p) ∧ Nat.Prime (4516 ^ 2 + 4516 - p) :=
  ⟨4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4517 : ∃ p : ℕ, p.Prime ∧ 4517 < p ∧ p < 2 * 4517 ∧ Nat.Prime (4517 ^ 2 - 4517 + p) ∧ Nat.Prime (4517 ^ 2 + 4517 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4518 : ∃ p : ℕ, p.Prime ∧ 4518 < p ∧ p < 2 * 4518 ∧ Nat.Prime (4518 ^ 2 - 4518 + p) ∧ Nat.Prime (4518 ^ 2 + 4518 - p) :=
  ⟨5861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4519 : ∃ p : ℕ, p.Prime ∧ 4519 < p ∧ p < 2 * 4519 ∧ Nat.Prime (4519 ^ 2 - 4519 + p) ∧ Nat.Prime (4519 ^ 2 + 4519 - p) :=
  ⟨4957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4520 : ∃ p : ℕ, p.Prime ∧ 4520 < p ∧ p < 2 * 4520 ∧ Nat.Prime (4520 ^ 2 - 4520 + p) ∧ Nat.Prime (4520 ^ 2 + 4520 - p) :=
  ⟨4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4521 : ∃ p : ℕ, p.Prime ∧ 4521 < p ∧ p < 2 * 4521 ∧ Nat.Prime (4521 ^ 2 - 4521 + p) ∧ Nat.Prime (4521 ^ 2 + 4521 - p) :=
  ⟨4663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4522 : ∃ p : ℕ, p.Prime ∧ 4522 < p ∧ p < 2 * 4522 ∧ Nat.Prime (4522 ^ 2 - 4522 + p) ∧ Nat.Prime (4522 ^ 2 + 4522 - p) :=
  ⟨4759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4523 : ∃ p : ℕ, p.Prime ∧ 4523 < p ∧ p < 2 * 4523 ∧ Nat.Prime (4523 ^ 2 - 4523 + p) ∧ Nat.Prime (4523 ^ 2 + 4523 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4524 : ∃ p : ℕ, p.Prime ∧ 4524 < p ∧ p < 2 * 4524 ∧ Nat.Prime (4524 ^ 2 - 4524 + p) ∧ Nat.Prime (4524 ^ 2 + 4524 - p) :=
  ⟨4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4525 : ∃ p : ℕ, p.Prime ∧ 4525 < p ∧ p < 2 * 4525 ∧ Nat.Prime (4525 ^ 2 - 4525 + p) ∧ Nat.Prime (4525 ^ 2 + 4525 - p) :=
  ⟨4813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4526 : ∃ p : ℕ, p.Prime ∧ 4526 < p ∧ p < 2 * 4526 ∧ Nat.Prime (4526 ^ 2 - 4526 + p) ∧ Nat.Prime (4526 ^ 2 + 4526 - p) :=
  ⟨4943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4527 : ∃ p : ℕ, p.Prime ∧ 4527 < p ∧ p < 2 * 4527 ∧ Nat.Prime (4527 ^ 2 - 4527 + p) ∧ Nat.Prime (4527 ^ 2 + 4527 - p) :=
  ⟨4759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4528 : ∃ p : ℕ, p.Prime ∧ 4528 < p ∧ p < 2 * 4528 ∧ Nat.Prime (4528 ^ 2 - 4528 + p) ∧ Nat.Prime (4528 ^ 2 + 4528 - p) :=
  ⟨4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4529 : ∃ p : ℕ, p.Prime ∧ 4529 < p ∧ p < 2 * 4529 ∧ Nat.Prime (4529 ^ 2 - 4529 + p) ∧ Nat.Prime (4529 ^ 2 + 4529 - p) :=
  ⟨5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4530 : ∃ p : ℕ, p.Prime ∧ 4530 < p ∧ p < 2 * 4530 ∧ Nat.Prime (4530 ^ 2 - 4530 + p) ∧ Nat.Prime (4530 ^ 2 + 4530 - p) :=
  ⟨4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4531 : ∃ p : ℕ, p.Prime ∧ 4531 < p ∧ p < 2 * 4531 ∧ Nat.Prime (4531 ^ 2 - 4531 + p) ∧ Nat.Prime (4531 ^ 2 + 4531 - p) :=
  ⟨4993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4532 : ∃ p : ℕ, p.Prime ∧ 4532 < p ∧ p < 2 * 4532 ∧ Nat.Prime (4532 ^ 2 - 4532 + p) ∧ Nat.Prime (4532 ^ 2 + 4532 - p) :=
  ⟨5849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4533 : ∃ p : ℕ, p.Prime ∧ 4533 < p ∧ p < 2 * 4533 ∧ Nat.Prime (4533 ^ 2 - 4533 + p) ∧ Nat.Prime (4533 ^ 2 + 4533 - p) :=
  ⟨4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4534 : ∃ p : ℕ, p.Prime ∧ 4534 < p ∧ p < 2 * 4534 ∧ Nat.Prime (4534 ^ 2 - 4534 + p) ∧ Nat.Prime (4534 ^ 2 + 4534 - p) :=
  ⟨4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4535 : ∃ p : ℕ, p.Prime ∧ 4535 < p ∧ p < 2 * 4535 ∧ Nat.Prime (4535 ^ 2 - 4535 + p) ∧ Nat.Prime (4535 ^ 2 + 4535 - p) :=
  ⟨5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4536 : ∃ p : ℕ, p.Prime ∧ 4536 < p ∧ p < 2 * 4536 ∧ Nat.Prime (4536 ^ 2 - 4536 + p) ∧ Nat.Prime (4536 ^ 2 + 4536 - p) :=
  ⟨4621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4537 : ∃ p : ℕ, p.Prime ∧ 4537 < p ∧ p < 2 * 4537 ∧ Nat.Prime (4537 ^ 2 - 4537 + p) ∧ Nat.Prime (4537 ^ 2 + 4537 - p) :=
  ⟨4789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4538 : ∃ p : ℕ, p.Prime ∧ 4538 < p ∧ p < 2 * 4538 ∧ Nat.Prime (4538 ^ 2 - 4538 + p) ∧ Nat.Prime (4538 ^ 2 + 4538 - p) :=
  ⟨5483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4539 : ∃ p : ℕ, p.Prime ∧ 4539 < p ∧ p < 2 * 4539 ∧ Nat.Prime (4539 ^ 2 - 4539 + p) ∧ Nat.Prime (4539 ^ 2 + 4539 - p) :=
  ⟨4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4540 : ∃ p : ℕ, p.Prime ∧ 4540 < p ∧ p < 2 * 4540 ∧ Nat.Prime (4540 ^ 2 - 4540 + p) ∧ Nat.Prime (4540 ^ 2 + 4540 - p) :=
  ⟨4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4541 : ∃ p : ℕ, p.Prime ∧ 4541 < p ∧ p < 2 * 4541 ∧ Nat.Prime (4541 ^ 2 - 4541 + p) ∧ Nat.Prime (4541 ^ 2 + 4541 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4542 : ∃ p : ℕ, p.Prime ∧ 4542 < p ∧ p < 2 * 4542 ∧ Nat.Prime (4542 ^ 2 - 4542 + p) ∧ Nat.Prime (4542 ^ 2 + 4542 - p) :=
  ⟨4987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4543 : ∃ p : ℕ, p.Prime ∧ 4543 < p ∧ p < 2 * 4543 ∧ Nat.Prime (4543 ^ 2 - 4543 + p) ∧ Nat.Prime (4543 ^ 2 + 4543 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4544 : ∃ p : ℕ, p.Prime ∧ 4544 < p ∧ p < 2 * 4544 ∧ Nat.Prime (4544 ^ 2 - 4544 + p) ∧ Nat.Prime (4544 ^ 2 + 4544 - p) :=
  ⟨4817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4545 : ∃ p : ℕ, p.Prime ∧ 4545 < p ∧ p < 2 * 4545 ∧ Nat.Prime (4545 ^ 2 - 4545 + p) ∧ Nat.Prime (4545 ^ 2 + 4545 - p) :=
  ⟨4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4546 : ∃ p : ℕ, p.Prime ∧ 4546 < p ∧ p < 2 * 4546 ∧ Nat.Prime (4546 ^ 2 - 4546 + p) ∧ Nat.Prime (4546 ^ 2 + 4546 - p) :=
  ⟨6373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4547 : ∃ p : ℕ, p.Prime ∧ 4547 < p ∧ p < 2 * 4547 ∧ Nat.Prime (4547 ^ 2 - 4547 + p) ∧ Nat.Prime (4547 ^ 2 + 4547 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4548 : ∃ p : ℕ, p.Prime ∧ 4548 < p ∧ p < 2 * 4548 ∧ Nat.Prime (4548 ^ 2 - 4548 + p) ∧ Nat.Prime (4548 ^ 2 + 4548 - p) :=
  ⟨5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4549 : ∃ p : ℕ, p.Prime ∧ 4549 < p ∧ p < 2 * 4549 ∧ Nat.Prime (4549 ^ 2 - 4549 + p) ∧ Nat.Prime (4549 ^ 2 + 4549 - p) :=
  ⟨4621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4550 : ∃ p : ℕ, p.Prime ∧ 4550 < p ∧ p < 2 * 4550 ∧ Nat.Prime (4550 ^ 2 - 4550 + p) ∧ Nat.Prime (4550 ^ 2 + 4550 - p) :=
  ⟨4703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4551 : ∃ p : ℕ, p.Prime ∧ 4551 < p ∧ p < 2 * 4551 ∧ Nat.Prime (4551 ^ 2 - 4551 + p) ∧ Nat.Prime (4551 ^ 2 + 4551 - p) :=
  ⟨4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4552 : ∃ p : ℕ, p.Prime ∧ 4552 < p ∧ p < 2 * 4552 ∧ Nat.Prime (4552 ^ 2 - 4552 + p) ∧ Nat.Prime (4552 ^ 2 + 4552 - p) :=
  ⟨5839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4553 : ∃ p : ℕ, p.Prime ∧ 4553 < p ∧ p < 2 * 4553 ∧ Nat.Prime (4553 ^ 2 - 4553 + p) ∧ Nat.Prime (4553 ^ 2 + 4553 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4554 : ∃ p : ℕ, p.Prime ∧ 4554 < p ∧ p < 2 * 4554 ∧ Nat.Prime (4554 ^ 2 - 4554 + p) ∧ Nat.Prime (4554 ^ 2 + 4554 - p) :=
  ⟨4679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4555 : ∃ p : ℕ, p.Prime ∧ 4555 < p ∧ p < 2 * 4555 ∧ Nat.Prime (4555 ^ 2 - 4555 + p) ∧ Nat.Prime (4555 ^ 2 + 4555 - p) :=
  ⟨4651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4556 : ∃ p : ℕ, p.Prime ∧ 4556 < p ∧ p < 2 * 4556 ∧ Nat.Prime (4556 ^ 2 - 4556 + p) ∧ Nat.Prime (4556 ^ 2 + 4556 - p) :=
  ⟨4643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4557 : ∃ p : ℕ, p.Prime ∧ 4557 < p ∧ p < 2 * 4557 ∧ Nat.Prime (4557 ^ 2 - 4557 + p) ∧ Nat.Prime (4557 ^ 2 + 4557 - p) :=
  ⟨4969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4558 : ∃ p : ℕ, p.Prime ∧ 4558 < p ∧ p < 2 * 4558 ∧ Nat.Prime (4558 ^ 2 - 4558 + p) ∧ Nat.Prime (4558 ^ 2 + 4558 - p) :=
  ⟨4723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4559 : ∃ p : ℕ, p.Prime ∧ 4559 < p ∧ p < 2 * 4559 ∧ Nat.Prime (4559 ^ 2 - 4559 + p) ∧ Nat.Prime (4559 ^ 2 + 4559 - p) :=
  ⟨4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4560 : ∃ p : ℕ, p.Prime ∧ 4560 < p ∧ p < 2 * 4560 ∧ Nat.Prime (4560 ^ 2 - 4560 + p) ∧ Nat.Prime (4560 ^ 2 + 4560 - p) :=
  ⟨4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4561 : ∃ p : ℕ, p.Prime ∧ 4561 < p ∧ p < 2 * 4561 ∧ Nat.Prime (4561 ^ 2 - 4561 + p) ∧ Nat.Prime (4561 ^ 2 + 4561 - p) :=
  ⟨4861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4562 : ∃ p : ℕ, p.Prime ∧ 4562 < p ∧ p < 2 * 4562 ∧ Nat.Prime (4562 ^ 2 - 4562 + p) ∧ Nat.Prime (4562 ^ 2 + 4562 - p) :=
  ⟨5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4563 : ∃ p : ℕ, p.Prime ∧ 4563 < p ∧ p < 2 * 4563 ∧ Nat.Prime (4563 ^ 2 - 4563 + p) ∧ Nat.Prime (4563 ^ 2 + 4563 - p) :=
  ⟨5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4564 : ∃ p : ℕ, p.Prime ∧ 4564 < p ∧ p < 2 * 4564 ∧ Nat.Prime (4564 ^ 2 - 4564 + p) ∧ Nat.Prime (4564 ^ 2 + 4564 - p) :=
  ⟨4957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4565 : ∃ p : ℕ, p.Prime ∧ 4565 < p ∧ p < 2 * 4565 ∧ Nat.Prime (4565 ^ 2 - 4565 + p) ∧ Nat.Prime (4565 ^ 2 + 4565 - p) :=
  ⟨4649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4566 : ∃ p : ℕ, p.Prime ∧ 4566 < p ∧ p < 2 * 4566 ∧ Nat.Prime (4566 ^ 2 - 4566 + p) ∧ Nat.Prime (4566 ^ 2 + 4566 - p) :=
  ⟨4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4567 : ∃ p : ℕ, p.Prime ∧ 4567 < p ∧ p < 2 * 4567 ∧ Nat.Prime (4567 ^ 2 - 4567 + p) ∧ Nat.Prime (4567 ^ 2 + 4567 - p) :=
  ⟨4969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4568 : ∃ p : ℕ, p.Prime ∧ 4568 < p ∧ p < 2 * 4568 ∧ Nat.Prime (4568 ^ 2 - 4568 + p) ∧ Nat.Prime (4568 ^ 2 + 4568 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4569 : ∃ p : ℕ, p.Prime ∧ 4569 < p ∧ p < 2 * 4569 ∧ Nat.Prime (4569 ^ 2 - 4569 + p) ∧ Nat.Prime (4569 ^ 2 + 4569 - p) :=
  ⟨4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4570 : ∃ p : ℕ, p.Prime ∧ 4570 < p ∧ p < 2 * 4570 ∧ Nat.Prime (4570 ^ 2 - 4570 + p) ∧ Nat.Prime (4570 ^ 2 + 4570 - p) :=
  ⟨5077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4571 : ∃ p : ℕ, p.Prime ∧ 4571 < p ∧ p < 2 * 4571 ∧ Nat.Prime (4571 ^ 2 - 4571 + p) ∧ Nat.Prime (4571 ^ 2 + 4571 - p) :=
  ⟨4649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4572 : ∃ p : ℕ, p.Prime ∧ 4572 < p ∧ p < 2 * 4572 ∧ Nat.Prime (4572 ^ 2 - 4572 + p) ∧ Nat.Prime (4572 ^ 2 + 4572 - p) :=
  ⟨5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4573 : ∃ p : ℕ, p.Prime ∧ 4573 < p ∧ p < 2 * 4573 ∧ Nat.Prime (4573 ^ 2 - 4573 + p) ∧ Nat.Prime (4573 ^ 2 + 4573 - p) :=
  ⟨4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4574 : ∃ p : ℕ, p.Prime ∧ 4574 < p ∧ p < 2 * 4574 ∧ Nat.Prime (4574 ^ 2 - 4574 + p) ∧ Nat.Prime (4574 ^ 2 + 4574 - p) :=
  ⟨5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4575 : ∃ p : ℕ, p.Prime ∧ 4575 < p ∧ p < 2 * 4575 ∧ Nat.Prime (4575 ^ 2 - 4575 + p) ∧ Nat.Prime (4575 ^ 2 + 4575 - p) :=
  ⟨4621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4576 : ∃ p : ℕ, p.Prime ∧ 4576 < p ∧ p < 2 * 4576 ∧ Nat.Prime (4576 ^ 2 - 4576 + p) ∧ Nat.Prime (4576 ^ 2 + 4576 - p) :=
  ⟨5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4577 : ∃ p : ℕ, p.Prime ∧ 4577 < p ∧ p < 2 * 4577 ∧ Nat.Prime (4577 ^ 2 - 4577 + p) ∧ Nat.Prime (4577 ^ 2 + 4577 - p) :=
  ⟨4889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4578 : ∃ p : ℕ, p.Prime ∧ 4578 < p ∧ p < 2 * 4578 ∧ Nat.Prime (4578 ^ 2 - 4578 + p) ∧ Nat.Prime (4578 ^ 2 + 4578 - p) :=
  ⟨4583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4579 : ∃ p : ℕ, p.Prime ∧ 4579 < p ∧ p < 2 * 4579 ∧ Nat.Prime (4579 ^ 2 - 4579 + p) ∧ Nat.Prime (4579 ^ 2 + 4579 - p) :=
  ⟨4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4580 : ∃ p : ℕ, p.Prime ∧ 4580 < p ∧ p < 2 * 4580 ∧ Nat.Prime (4580 ^ 2 - 4580 + p) ∧ Nat.Prime (4580 ^ 2 + 4580 - p) :=
  ⟨4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4581 : ∃ p : ℕ, p.Prime ∧ 4581 < p ∧ p < 2 * 4581 ∧ Nat.Prime (4581 ^ 2 - 4581 + p) ∧ Nat.Prime (4581 ^ 2 + 4581 - p) :=
  ⟨4973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4582 : ∃ p : ℕ, p.Prime ∧ 4582 < p ∧ p < 2 * 4582 ∧ Nat.Prime (4582 ^ 2 - 4582 + p) ∧ Nat.Prime (4582 ^ 2 + 4582 - p) :=
  ⟨4987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4583 : ∃ p : ℕ, p.Prime ∧ 4583 < p ∧ p < 2 * 4583 ∧ Nat.Prime (4583 ^ 2 - 4583 + p) ∧ Nat.Prime (4583 ^ 2 + 4583 - p) :=
  ⟨5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4584 : ∃ p : ℕ, p.Prime ∧ 4584 < p ∧ p < 2 * 4584 ∧ Nat.Prime (4584 ^ 2 - 4584 + p) ∧ Nat.Prime (4584 ^ 2 + 4584 - p) :=
  ⟨4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4585 : ∃ p : ℕ, p.Prime ∧ 4585 < p ∧ p < 2 * 4585 ∧ Nat.Prime (4585 ^ 2 - 4585 + p) ∧ Nat.Prime (4585 ^ 2 + 4585 - p) :=
  ⟨4639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4586 : ∃ p : ℕ, p.Prime ∧ 4586 < p ∧ p < 2 * 4586 ∧ Nat.Prime (4586 ^ 2 - 4586 + p) ∧ Nat.Prime (4586 ^ 2 + 4586 - p) :=
  ⟨5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4587 : ∃ p : ℕ, p.Prime ∧ 4587 < p ∧ p < 2 * 4587 ∧ Nat.Prime (4587 ^ 2 - 4587 + p) ∧ Nat.Prime (4587 ^ 2 + 4587 - p) :=
  ⟨4909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4588 : ∃ p : ℕ, p.Prime ∧ 4588 < p ∧ p < 2 * 4588 ∧ Nat.Prime (4588 ^ 2 - 4588 + p) ∧ Nat.Prime (4588 ^ 2 + 4588 - p) :=
  ⟨4603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4589 : ∃ p : ℕ, p.Prime ∧ 4589 < p ∧ p < 2 * 4589 ∧ Nat.Prime (4589 ^ 2 - 4589 + p) ∧ Nat.Prime (4589 ^ 2 + 4589 - p) :=
  ⟨4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4590 : ∃ p : ℕ, p.Prime ∧ 4590 < p ∧ p < 2 * 4590 ∧ Nat.Prime (4590 ^ 2 - 4590 + p) ∧ Nat.Prime (4590 ^ 2 + 4590 - p) :=
  ⟨5011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4591 : ∃ p : ℕ, p.Prime ∧ 4591 < p ∧ p < 2 * 4591 ∧ Nat.Prime (4591 ^ 2 - 4591 + p) ∧ Nat.Prime (4591 ^ 2 + 4591 - p) :=
  ⟨5743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4592 : ∃ p : ℕ, p.Prime ∧ 4592 < p ∧ p < 2 * 4592 ∧ Nat.Prime (4592 ^ 2 - 4592 + p) ∧ Nat.Prime (4592 ^ 2 + 4592 - p) :=
  ⟨4967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4593 : ∃ p : ℕ, p.Prime ∧ 4593 < p ∧ p < 2 * 4593 ∧ Nat.Prime (4593 ^ 2 - 4593 + p) ∧ Nat.Prime (4593 ^ 2 + 4593 - p) :=
  ⟨4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4594 : ∃ p : ℕ, p.Prime ∧ 4594 < p ∧ p < 2 * 4594 ∧ Nat.Prime (4594 ^ 2 - 4594 + p) ∧ Nat.Prime (4594 ^ 2 + 4594 - p) :=
  ⟨4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4595 : ∃ p : ℕ, p.Prime ∧ 4595 < p ∧ p < 2 * 4595 ∧ Nat.Prime (4595 ^ 2 - 4595 + p) ∧ Nat.Prime (4595 ^ 2 + 4595 - p) :=
  ⟨4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4596 : ∃ p : ℕ, p.Prime ∧ 4596 < p ∧ p < 2 * 4596 ∧ Nat.Prime (4596 ^ 2 - 4596 + p) ∧ Nat.Prime (4596 ^ 2 + 4596 - p) :=
  ⟨4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4597 : ∃ p : ℕ, p.Prime ∧ 4597 < p ∧ p < 2 * 4597 ∧ Nat.Prime (4597 ^ 2 - 4597 + p) ∧ Nat.Prime (4597 ^ 2 + 4597 - p) :=
  ⟨5827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4598 : ∃ p : ℕ, p.Prime ∧ 4598 < p ∧ p < 2 * 4598 ∧ Nat.Prime (4598 ^ 2 - 4598 + p) ∧ Nat.Prime (4598 ^ 2 + 4598 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4599 : ∃ p : ℕ, p.Prime ∧ 4599 < p ∧ p < 2 * 4599 ∧ Nat.Prime (4599 ^ 2 - 4599 + p) ∧ Nat.Prime (4599 ^ 2 + 4599 - p) :=
  ⟨4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4600 : ∃ p : ℕ, p.Prime ∧ 4600 < p ∧ p < 2 * 4600 ∧ Nat.Prime (4600 ^ 2 - 4600 + p) ∧ Nat.Prime (4600 ^ 2 + 4600 - p) :=
  ⟨5101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4501_4520 (n : ℕ) (hlo : 4501 ≤ n) (hhi : n ≤ 4520) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4501
  · exact exists_4502
  · exact exists_4503
  · exact exists_4504
  · exact exists_4505
  · exact exists_4506
  · exact exists_4507
  · exact exists_4508
  · exact exists_4509
  · exact exists_4510
  · exact exists_4511
  · exact exists_4512
  · exact exists_4513
  · exact exists_4514
  · exact exists_4515
  · exact exists_4516
  · exact exists_4517
  · exact exists_4518
  · exact exists_4519
  · exact exists_4520
private theorem exists_block_4521_4540 (n : ℕ) (hlo : 4521 ≤ n) (hhi : n ≤ 4540) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4521
  · exact exists_4522
  · exact exists_4523
  · exact exists_4524
  · exact exists_4525
  · exact exists_4526
  · exact exists_4527
  · exact exists_4528
  · exact exists_4529
  · exact exists_4530
  · exact exists_4531
  · exact exists_4532
  · exact exists_4533
  · exact exists_4534
  · exact exists_4535
  · exact exists_4536
  · exact exists_4537
  · exact exists_4538
  · exact exists_4539
  · exact exists_4540
private theorem exists_block_4541_4560 (n : ℕ) (hlo : 4541 ≤ n) (hhi : n ≤ 4560) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4541
  · exact exists_4542
  · exact exists_4543
  · exact exists_4544
  · exact exists_4545
  · exact exists_4546
  · exact exists_4547
  · exact exists_4548
  · exact exists_4549
  · exact exists_4550
  · exact exists_4551
  · exact exists_4552
  · exact exists_4553
  · exact exists_4554
  · exact exists_4555
  · exact exists_4556
  · exact exists_4557
  · exact exists_4558
  · exact exists_4559
  · exact exists_4560
private theorem exists_block_4561_4580 (n : ℕ) (hlo : 4561 ≤ n) (hhi : n ≤ 4580) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4561
  · exact exists_4562
  · exact exists_4563
  · exact exists_4564
  · exact exists_4565
  · exact exists_4566
  · exact exists_4567
  · exact exists_4568
  · exact exists_4569
  · exact exists_4570
  · exact exists_4571
  · exact exists_4572
  · exact exists_4573
  · exact exists_4574
  · exact exists_4575
  · exact exists_4576
  · exact exists_4577
  · exact exists_4578
  · exact exists_4579
  · exact exists_4580
private theorem exists_block_4581_4600 (n : ℕ) (hlo : 4581 ≤ n) (hhi : n ≤ 4600) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_4581
  · exact exists_4582
  · exact exists_4583
  · exact exists_4584
  · exact exists_4585
  · exact exists_4586
  · exact exists_4587
  · exact exists_4588
  · exact exists_4589
  · exact exists_4590
  · exact exists_4591
  · exact exists_4592
  · exact exists_4593
  · exact exists_4594
  · exact exists_4595
  · exact exists_4596
  · exact exists_4597
  · exact exists_4598
  · exact exists_4599
  · exact exists_4600

private theorem exists_of_range (n : ℕ) (hn : 4500 < n) (hN : n ≤ 4600) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  rcases Nat.lt_or_ge n 4521 with h4521 | h4521
  · exact exists_block_4501_4520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4521)
  rcases Nat.lt_or_ge n 4541 with h4541 | h4541
  · exact exists_block_4521_4540 n h4521 (Nat.lt_succ_iff.mp h4541)
  rcases Nat.lt_or_ge n 4561 with h4561 | h4561
  · exact exists_block_4541_4560 n h4541 (Nat.lt_succ_iff.mp h4561)
  rcases Nat.lt_or_ge n 4581 with h4581 | h4581
  · exact exists_block_4561_4580 n h4561 (Nat.lt_succ_iff.mp h4581)
  exact exists_block_4581_4600 n h4581 hN

def H1 : Prop :=
  ∀ n : ℕ, 4500 < n → n ≤ 4600 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

def H2 : Prop :=
  ∀ n : ℕ, 3512 < n → 3568 < n → 4600 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 n c0 c1 hn
  rcases Nat.lt_or_ge 4600 n with h | h
  · exact h2 n c0 c1 h
  · exact h1 n hn h

end OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1
