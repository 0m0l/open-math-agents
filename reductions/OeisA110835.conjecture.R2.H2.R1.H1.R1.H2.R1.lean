import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of OeisA110835.conjecture.R2.H2.R1.H1.R1 at x = 650 (cases in [501, 650]). -/

namespace OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1

private theorem exists_501 : ∃ p : ℕ, p.Prime ∧ 501 < p ∧ p ≤ 501 + (501).sqrt + 3 + 3 * (2 * (501).sqrt + 3).sqrt := by
  refine ⟨503, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (501).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (501).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (501)])
  omega
private theorem exists_502 : ∃ p : ℕ, p.Prime ∧ 502 < p ∧ p ≤ 502 + (502).sqrt + 3 + 3 * (2 * (502).sqrt + 3).sqrt := by
  refine ⟨503, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (502).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (502).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (502)])
  omega
private theorem exists_503 : ∃ p : ℕ, p.Prime ∧ 503 < p ∧ p ≤ 503 + (503).sqrt + 3 + 3 * (2 * (503).sqrt + 3).sqrt := by
  refine ⟨509, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (503).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (503).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (503)])
  omega
private theorem exists_504 : ∃ p : ℕ, p.Prime ∧ 504 < p ∧ p ≤ 504 + (504).sqrt + 3 + 3 * (2 * (504).sqrt + 3).sqrt := by
  refine ⟨509, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (504).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (504).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (504)])
  omega
private theorem exists_505 : ∃ p : ℕ, p.Prime ∧ 505 < p ∧ p ≤ 505 + (505).sqrt + 3 + 3 * (2 * (505).sqrt + 3).sqrt := by
  refine ⟨509, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (505).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (505).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (505)])
  omega
private theorem exists_506 : ∃ p : ℕ, p.Prime ∧ 506 < p ∧ p ≤ 506 + (506).sqrt + 3 + 3 * (2 * (506).sqrt + 3).sqrt := by
  refine ⟨509, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (506).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (506).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (506)])
  omega
private theorem exists_507 : ∃ p : ℕ, p.Prime ∧ 507 < p ∧ p ≤ 507 + (507).sqrt + 3 + 3 * (2 * (507).sqrt + 3).sqrt := by
  refine ⟨509, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (507).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (507).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (507)])
  omega
private theorem exists_508 : ∃ p : ℕ, p.Prime ∧ 508 < p ∧ p ≤ 508 + (508).sqrt + 3 + 3 * (2 * (508).sqrt + 3).sqrt := by
  refine ⟨509, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (508).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (508).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (508)])
  omega
private theorem exists_509 : ∃ p : ℕ, p.Prime ∧ 509 < p ∧ p ≤ 509 + (509).sqrt + 3 + 3 * (2 * (509).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (509).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (509).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (509)])
  omega
private theorem exists_510 : ∃ p : ℕ, p.Prime ∧ 510 < p ∧ p ≤ 510 + (510).sqrt + 3 + 3 * (2 * (510).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (510).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (510).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (510)])
  omega
private theorem exists_511 : ∃ p : ℕ, p.Prime ∧ 511 < p ∧ p ≤ 511 + (511).sqrt + 3 + 3 * (2 * (511).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (511).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (511).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (511)])
  omega
private theorem exists_512 : ∃ p : ℕ, p.Prime ∧ 512 < p ∧ p ≤ 512 + (512).sqrt + 3 + 3 * (2 * (512).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (512).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (512).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (512)])
  omega
private theorem exists_513 : ∃ p : ℕ, p.Prime ∧ 513 < p ∧ p ≤ 513 + (513).sqrt + 3 + 3 * (2 * (513).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (513).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (513).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (513)])
  omega
private theorem exists_514 : ∃ p : ℕ, p.Prime ∧ 514 < p ∧ p ≤ 514 + (514).sqrt + 3 + 3 * (2 * (514).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (514).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (514).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (514)])
  omega
private theorem exists_515 : ∃ p : ℕ, p.Prime ∧ 515 < p ∧ p ≤ 515 + (515).sqrt + 3 + 3 * (2 * (515).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (515).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (515).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (515)])
  omega
private theorem exists_516 : ∃ p : ℕ, p.Prime ∧ 516 < p ∧ p ≤ 516 + (516).sqrt + 3 + 3 * (2 * (516).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (516).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (516).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (516)])
  omega
private theorem exists_517 : ∃ p : ℕ, p.Prime ∧ 517 < p ∧ p ≤ 517 + (517).sqrt + 3 + 3 * (2 * (517).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (517).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (517).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (517)])
  omega
private theorem exists_518 : ∃ p : ℕ, p.Prime ∧ 518 < p ∧ p ≤ 518 + (518).sqrt + 3 + 3 * (2 * (518).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (518).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (518).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (518)])
  omega
private theorem exists_519 : ∃ p : ℕ, p.Prime ∧ 519 < p ∧ p ≤ 519 + (519).sqrt + 3 + 3 * (2 * (519).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (519).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (519).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (519)])
  omega
private theorem exists_520 : ∃ p : ℕ, p.Prime ∧ 520 < p ∧ p ≤ 520 + (520).sqrt + 3 + 3 * (2 * (520).sqrt + 3).sqrt := by
  refine ⟨521, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (520).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (520).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (520)])
  omega
private theorem exists_521 : ∃ p : ℕ, p.Prime ∧ 521 < p ∧ p ≤ 521 + (521).sqrt + 3 + 3 * (2 * (521).sqrt + 3).sqrt := by
  refine ⟨523, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (521).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (521).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (521)])
  omega
private theorem exists_522 : ∃ p : ℕ, p.Prime ∧ 522 < p ∧ p ≤ 522 + (522).sqrt + 3 + 3 * (2 * (522).sqrt + 3).sqrt := by
  refine ⟨523, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (522).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (522).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (522)])
  omega
private theorem exists_523 : ∃ p : ℕ, p.Prime ∧ 523 < p ∧ p ≤ 523 + (523).sqrt + 3 + 3 * (2 * (523).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (523).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (523).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (523)])
  omega
private theorem exists_524 : ∃ p : ℕ, p.Prime ∧ 524 < p ∧ p ≤ 524 + (524).sqrt + 3 + 3 * (2 * (524).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (524).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (524).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (524)])
  omega
private theorem exists_525 : ∃ p : ℕ, p.Prime ∧ 525 < p ∧ p ≤ 525 + (525).sqrt + 3 + 3 * (2 * (525).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (525).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (525).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (525)])
  omega
private theorem exists_526 : ∃ p : ℕ, p.Prime ∧ 526 < p ∧ p ≤ 526 + (526).sqrt + 3 + 3 * (2 * (526).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (526).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (526).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (526)])
  omega
private theorem exists_527 : ∃ p : ℕ, p.Prime ∧ 527 < p ∧ p ≤ 527 + (527).sqrt + 3 + 3 * (2 * (527).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (527).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (527).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (527)])
  omega
private theorem exists_528 : ∃ p : ℕ, p.Prime ∧ 528 < p ∧ p ≤ 528 + (528).sqrt + 3 + 3 * (2 * (528).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 22 ≤ (528).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 6 ≤ (2 * (528).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (528)])
  omega
private theorem exists_529 : ∃ p : ℕ, p.Prime ∧ 529 < p ∧ p ≤ 529 + (529).sqrt + 3 + 3 * (2 * (529).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (529).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (529).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (529)])
  omega
private theorem exists_530 : ∃ p : ℕ, p.Prime ∧ 530 < p ∧ p ≤ 530 + (530).sqrt + 3 + 3 * (2 * (530).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (530).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (530).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (530)])
  omega
private theorem exists_531 : ∃ p : ℕ, p.Prime ∧ 531 < p ∧ p ≤ 531 + (531).sqrt + 3 + 3 * (2 * (531).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (531).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (531).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (531)])
  omega
private theorem exists_532 : ∃ p : ℕ, p.Prime ∧ 532 < p ∧ p ≤ 532 + (532).sqrt + 3 + 3 * (2 * (532).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (532).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (532).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (532)])
  omega
private theorem exists_533 : ∃ p : ℕ, p.Prime ∧ 533 < p ∧ p ≤ 533 + (533).sqrt + 3 + 3 * (2 * (533).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (533).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (533).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (533)])
  omega
private theorem exists_534 : ∃ p : ℕ, p.Prime ∧ 534 < p ∧ p ≤ 534 + (534).sqrt + 3 + 3 * (2 * (534).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (534).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (534).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (534)])
  omega
private theorem exists_535 : ∃ p : ℕ, p.Prime ∧ 535 < p ∧ p ≤ 535 + (535).sqrt + 3 + 3 * (2 * (535).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (535).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (535).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (535)])
  omega
private theorem exists_536 : ∃ p : ℕ, p.Prime ∧ 536 < p ∧ p ≤ 536 + (536).sqrt + 3 + 3 * (2 * (536).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (536).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (536).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (536)])
  omega
private theorem exists_537 : ∃ p : ℕ, p.Prime ∧ 537 < p ∧ p ≤ 537 + (537).sqrt + 3 + 3 * (2 * (537).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (537).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (537).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (537)])
  omega
private theorem exists_538 : ∃ p : ℕ, p.Prime ∧ 538 < p ∧ p ≤ 538 + (538).sqrt + 3 + 3 * (2 * (538).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (538).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (538).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (538)])
  omega
private theorem exists_539 : ∃ p : ℕ, p.Prime ∧ 539 < p ∧ p ≤ 539 + (539).sqrt + 3 + 3 * (2 * (539).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (539).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (539).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (539)])
  omega
private theorem exists_540 : ∃ p : ℕ, p.Prime ∧ 540 < p ∧ p ≤ 540 + (540).sqrt + 3 + 3 * (2 * (540).sqrt + 3).sqrt := by
  refine ⟨541, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (540).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (540).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (540)])
  omega
private theorem exists_541 : ∃ p : ℕ, p.Prime ∧ 541 < p ∧ p ≤ 541 + (541).sqrt + 3 + 3 * (2 * (541).sqrt + 3).sqrt := by
  refine ⟨547, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (541).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (541).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (541)])
  omega
private theorem exists_542 : ∃ p : ℕ, p.Prime ∧ 542 < p ∧ p ≤ 542 + (542).sqrt + 3 + 3 * (2 * (542).sqrt + 3).sqrt := by
  refine ⟨547, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (542).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (542).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (542)])
  omega
private theorem exists_543 : ∃ p : ℕ, p.Prime ∧ 543 < p ∧ p ≤ 543 + (543).sqrt + 3 + 3 * (2 * (543).sqrt + 3).sqrt := by
  refine ⟨547, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (543).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (543).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (543)])
  omega
private theorem exists_544 : ∃ p : ℕ, p.Prime ∧ 544 < p ∧ p ≤ 544 + (544).sqrt + 3 + 3 * (2 * (544).sqrt + 3).sqrt := by
  refine ⟨547, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (544).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (544).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (544)])
  omega
private theorem exists_545 : ∃ p : ℕ, p.Prime ∧ 545 < p ∧ p ≤ 545 + (545).sqrt + 3 + 3 * (2 * (545).sqrt + 3).sqrt := by
  refine ⟨547, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (545).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (545).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (545)])
  omega
private theorem exists_546 : ∃ p : ℕ, p.Prime ∧ 546 < p ∧ p ≤ 546 + (546).sqrt + 3 + 3 * (2 * (546).sqrt + 3).sqrt := by
  refine ⟨547, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (546).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (546).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (546)])
  omega
private theorem exists_547 : ∃ p : ℕ, p.Prime ∧ 547 < p ∧ p ≤ 547 + (547).sqrt + 3 + 3 * (2 * (547).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (547).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (547).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (547)])
  omega
private theorem exists_548 : ∃ p : ℕ, p.Prime ∧ 548 < p ∧ p ≤ 548 + (548).sqrt + 3 + 3 * (2 * (548).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (548).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (548).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (548)])
  omega
private theorem exists_549 : ∃ p : ℕ, p.Prime ∧ 549 < p ∧ p ≤ 549 + (549).sqrt + 3 + 3 * (2 * (549).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (549).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (549).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (549)])
  omega
private theorem exists_550 : ∃ p : ℕ, p.Prime ∧ 550 < p ∧ p ≤ 550 + (550).sqrt + 3 + 3 * (2 * (550).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (550).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (550).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (550)])
  omega
private theorem exists_551 : ∃ p : ℕ, p.Prime ∧ 551 < p ∧ p ≤ 551 + (551).sqrt + 3 + 3 * (2 * (551).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (551).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (551).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (551)])
  omega
private theorem exists_552 : ∃ p : ℕ, p.Prime ∧ 552 < p ∧ p ≤ 552 + (552).sqrt + 3 + 3 * (2 * (552).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (552).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (552).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (552)])
  omega
private theorem exists_553 : ∃ p : ℕ, p.Prime ∧ 553 < p ∧ p ≤ 553 + (553).sqrt + 3 + 3 * (2 * (553).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (553).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (553).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (553)])
  omega
private theorem exists_554 : ∃ p : ℕ, p.Prime ∧ 554 < p ∧ p ≤ 554 + (554).sqrt + 3 + 3 * (2 * (554).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (554).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (554).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (554)])
  omega
private theorem exists_555 : ∃ p : ℕ, p.Prime ∧ 555 < p ∧ p ≤ 555 + (555).sqrt + 3 + 3 * (2 * (555).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (555).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (555).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (555)])
  omega
private theorem exists_556 : ∃ p : ℕ, p.Prime ∧ 556 < p ∧ p ≤ 556 + (556).sqrt + 3 + 3 * (2 * (556).sqrt + 3).sqrt := by
  refine ⟨557, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (556).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (556).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (556)])
  omega
private theorem exists_557 : ∃ p : ℕ, p.Prime ∧ 557 < p ∧ p ≤ 557 + (557).sqrt + 3 + 3 * (2 * (557).sqrt + 3).sqrt := by
  refine ⟨563, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (557).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (557).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (557)])
  omega
private theorem exists_558 : ∃ p : ℕ, p.Prime ∧ 558 < p ∧ p ≤ 558 + (558).sqrt + 3 + 3 * (2 * (558).sqrt + 3).sqrt := by
  refine ⟨563, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (558).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (558).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (558)])
  omega
private theorem exists_559 : ∃ p : ℕ, p.Prime ∧ 559 < p ∧ p ≤ 559 + (559).sqrt + 3 + 3 * (2 * (559).sqrt + 3).sqrt := by
  refine ⟨563, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (559).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (559).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (559)])
  omega
private theorem exists_560 : ∃ p : ℕ, p.Prime ∧ 560 < p ∧ p ≤ 560 + (560).sqrt + 3 + 3 * (2 * (560).sqrt + 3).sqrt := by
  refine ⟨563, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (560).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (560).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (560)])
  omega
private theorem exists_561 : ∃ p : ℕ, p.Prime ∧ 561 < p ∧ p ≤ 561 + (561).sqrt + 3 + 3 * (2 * (561).sqrt + 3).sqrt := by
  refine ⟨563, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (561).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (561).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (561)])
  omega
private theorem exists_562 : ∃ p : ℕ, p.Prime ∧ 562 < p ∧ p ≤ 562 + (562).sqrt + 3 + 3 * (2 * (562).sqrt + 3).sqrt := by
  refine ⟨563, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (562).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (562).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (562)])
  omega
private theorem exists_563 : ∃ p : ℕ, p.Prime ∧ 563 < p ∧ p ≤ 563 + (563).sqrt + 3 + 3 * (2 * (563).sqrt + 3).sqrt := by
  refine ⟨569, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (563).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (563).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (563)])
  omega
private theorem exists_564 : ∃ p : ℕ, p.Prime ∧ 564 < p ∧ p ≤ 564 + (564).sqrt + 3 + 3 * (2 * (564).sqrt + 3).sqrt := by
  refine ⟨569, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (564).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (564).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (564)])
  omega
private theorem exists_565 : ∃ p : ℕ, p.Prime ∧ 565 < p ∧ p ≤ 565 + (565).sqrt + 3 + 3 * (2 * (565).sqrt + 3).sqrt := by
  refine ⟨569, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (565).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (565).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (565)])
  omega
private theorem exists_566 : ∃ p : ℕ, p.Prime ∧ 566 < p ∧ p ≤ 566 + (566).sqrt + 3 + 3 * (2 * (566).sqrt + 3).sqrt := by
  refine ⟨569, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (566).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (566).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (566)])
  omega
private theorem exists_567 : ∃ p : ℕ, p.Prime ∧ 567 < p ∧ p ≤ 567 + (567).sqrt + 3 + 3 * (2 * (567).sqrt + 3).sqrt := by
  refine ⟨569, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (567).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (567).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (567)])
  omega
private theorem exists_568 : ∃ p : ℕ, p.Prime ∧ 568 < p ∧ p ≤ 568 + (568).sqrt + 3 + 3 * (2 * (568).sqrt + 3).sqrt := by
  refine ⟨569, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (568).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (568).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (568)])
  omega
private theorem exists_569 : ∃ p : ℕ, p.Prime ∧ 569 < p ∧ p ≤ 569 + (569).sqrt + 3 + 3 * (2 * (569).sqrt + 3).sqrt := by
  refine ⟨571, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (569).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (569).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (569)])
  omega
private theorem exists_570 : ∃ p : ℕ, p.Prime ∧ 570 < p ∧ p ≤ 570 + (570).sqrt + 3 + 3 * (2 * (570).sqrt + 3).sqrt := by
  refine ⟨571, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (570).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (570).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (570)])
  omega
private theorem exists_571 : ∃ p : ℕ, p.Prime ∧ 571 < p ∧ p ≤ 571 + (571).sqrt + 3 + 3 * (2 * (571).sqrt + 3).sqrt := by
  refine ⟨577, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (571).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (571).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (571)])
  omega
private theorem exists_572 : ∃ p : ℕ, p.Prime ∧ 572 < p ∧ p ≤ 572 + (572).sqrt + 3 + 3 * (2 * (572).sqrt + 3).sqrt := by
  refine ⟨577, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (572).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (572).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (572)])
  omega
private theorem exists_573 : ∃ p : ℕ, p.Prime ∧ 573 < p ∧ p ≤ 573 + (573).sqrt + 3 + 3 * (2 * (573).sqrt + 3).sqrt := by
  refine ⟨577, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (573).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (573).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (573)])
  omega
private theorem exists_574 : ∃ p : ℕ, p.Prime ∧ 574 < p ∧ p ≤ 574 + (574).sqrt + 3 + 3 * (2 * (574).sqrt + 3).sqrt := by
  refine ⟨577, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (574).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (574).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (574)])
  omega
private theorem exists_575 : ∃ p : ℕ, p.Prime ∧ 575 < p ∧ p ≤ 575 + (575).sqrt + 3 + 3 * (2 * (575).sqrt + 3).sqrt := by
  refine ⟨577, by norm_num, by norm_num, ?_⟩
  have hs1 : 23 ≤ (575).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (575).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (575)])
  omega
private theorem exists_576 : ∃ p : ℕ, p.Prime ∧ 576 < p ∧ p ≤ 576 + (576).sqrt + 3 + 3 * (2 * (576).sqrt + 3).sqrt := by
  refine ⟨577, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (576).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (576).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (576)])
  omega
private theorem exists_577 : ∃ p : ℕ, p.Prime ∧ 577 < p ∧ p ≤ 577 + (577).sqrt + 3 + 3 * (2 * (577).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (577).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (577).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (577)])
  omega
private theorem exists_578 : ∃ p : ℕ, p.Prime ∧ 578 < p ∧ p ≤ 578 + (578).sqrt + 3 + 3 * (2 * (578).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (578).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (578).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (578)])
  omega
private theorem exists_579 : ∃ p : ℕ, p.Prime ∧ 579 < p ∧ p ≤ 579 + (579).sqrt + 3 + 3 * (2 * (579).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (579).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (579).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (579)])
  omega
private theorem exists_580 : ∃ p : ℕ, p.Prime ∧ 580 < p ∧ p ≤ 580 + (580).sqrt + 3 + 3 * (2 * (580).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (580).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (580).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (580)])
  omega
private theorem exists_581 : ∃ p : ℕ, p.Prime ∧ 581 < p ∧ p ≤ 581 + (581).sqrt + 3 + 3 * (2 * (581).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (581).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (581).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (581)])
  omega
private theorem exists_582 : ∃ p : ℕ, p.Prime ∧ 582 < p ∧ p ≤ 582 + (582).sqrt + 3 + 3 * (2 * (582).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (582).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (582).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (582)])
  omega
private theorem exists_583 : ∃ p : ℕ, p.Prime ∧ 583 < p ∧ p ≤ 583 + (583).sqrt + 3 + 3 * (2 * (583).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (583).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (583).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (583)])
  omega
private theorem exists_584 : ∃ p : ℕ, p.Prime ∧ 584 < p ∧ p ≤ 584 + (584).sqrt + 3 + 3 * (2 * (584).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (584).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (584).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (584)])
  omega
private theorem exists_585 : ∃ p : ℕ, p.Prime ∧ 585 < p ∧ p ≤ 585 + (585).sqrt + 3 + 3 * (2 * (585).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (585).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (585).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (585)])
  omega
private theorem exists_586 : ∃ p : ℕ, p.Prime ∧ 586 < p ∧ p ≤ 586 + (586).sqrt + 3 + 3 * (2 * (586).sqrt + 3).sqrt := by
  refine ⟨587, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (586).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (586).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (586)])
  omega
private theorem exists_587 : ∃ p : ℕ, p.Prime ∧ 587 < p ∧ p ≤ 587 + (587).sqrt + 3 + 3 * (2 * (587).sqrt + 3).sqrt := by
  refine ⟨593, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (587).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (587).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (587)])
  omega
private theorem exists_588 : ∃ p : ℕ, p.Prime ∧ 588 < p ∧ p ≤ 588 + (588).sqrt + 3 + 3 * (2 * (588).sqrt + 3).sqrt := by
  refine ⟨593, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (588).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (588).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (588)])
  omega
private theorem exists_589 : ∃ p : ℕ, p.Prime ∧ 589 < p ∧ p ≤ 589 + (589).sqrt + 3 + 3 * (2 * (589).sqrt + 3).sqrt := by
  refine ⟨593, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (589).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (589).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (589)])
  omega
private theorem exists_590 : ∃ p : ℕ, p.Prime ∧ 590 < p ∧ p ≤ 590 + (590).sqrt + 3 + 3 * (2 * (590).sqrt + 3).sqrt := by
  refine ⟨593, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (590).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (590).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (590)])
  omega
private theorem exists_591 : ∃ p : ℕ, p.Prime ∧ 591 < p ∧ p ≤ 591 + (591).sqrt + 3 + 3 * (2 * (591).sqrt + 3).sqrt := by
  refine ⟨593, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (591).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (591).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (591)])
  omega
private theorem exists_592 : ∃ p : ℕ, p.Prime ∧ 592 < p ∧ p ≤ 592 + (592).sqrt + 3 + 3 * (2 * (592).sqrt + 3).sqrt := by
  refine ⟨593, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (592).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (592).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (592)])
  omega
private theorem exists_593 : ∃ p : ℕ, p.Prime ∧ 593 < p ∧ p ≤ 593 + (593).sqrt + 3 + 3 * (2 * (593).sqrt + 3).sqrt := by
  refine ⟨599, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (593).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (593).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (593)])
  omega
private theorem exists_594 : ∃ p : ℕ, p.Prime ∧ 594 < p ∧ p ≤ 594 + (594).sqrt + 3 + 3 * (2 * (594).sqrt + 3).sqrt := by
  refine ⟨599, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (594).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (594).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (594)])
  omega
private theorem exists_595 : ∃ p : ℕ, p.Prime ∧ 595 < p ∧ p ≤ 595 + (595).sqrt + 3 + 3 * (2 * (595).sqrt + 3).sqrt := by
  refine ⟨599, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (595).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (595).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (595)])
  omega
private theorem exists_596 : ∃ p : ℕ, p.Prime ∧ 596 < p ∧ p ≤ 596 + (596).sqrt + 3 + 3 * (2 * (596).sqrt + 3).sqrt := by
  refine ⟨599, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (596).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (596).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (596)])
  omega
private theorem exists_597 : ∃ p : ℕ, p.Prime ∧ 597 < p ∧ p ≤ 597 + (597).sqrt + 3 + 3 * (2 * (597).sqrt + 3).sqrt := by
  refine ⟨599, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (597).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (597).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (597)])
  omega
private theorem exists_598 : ∃ p : ℕ, p.Prime ∧ 598 < p ∧ p ≤ 598 + (598).sqrt + 3 + 3 * (2 * (598).sqrt + 3).sqrt := by
  refine ⟨599, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (598).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (598).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (598)])
  omega
private theorem exists_599 : ∃ p : ℕ, p.Prime ∧ 599 < p ∧ p ≤ 599 + (599).sqrt + 3 + 3 * (2 * (599).sqrt + 3).sqrt := by
  refine ⟨601, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (599).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (599).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (599)])
  omega
private theorem exists_600 : ∃ p : ℕ, p.Prime ∧ 600 < p ∧ p ≤ 600 + (600).sqrt + 3 + 3 * (2 * (600).sqrt + 3).sqrt := by
  refine ⟨601, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (600).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (600).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (600)])
  omega
private theorem exists_601 : ∃ p : ℕ, p.Prime ∧ 601 < p ∧ p ≤ 601 + (601).sqrt + 3 + 3 * (2 * (601).sqrt + 3).sqrt := by
  refine ⟨607, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (601).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (601).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (601)])
  omega
private theorem exists_602 : ∃ p : ℕ, p.Prime ∧ 602 < p ∧ p ≤ 602 + (602).sqrt + 3 + 3 * (2 * (602).sqrt + 3).sqrt := by
  refine ⟨607, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (602).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (602).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (602)])
  omega
private theorem exists_603 : ∃ p : ℕ, p.Prime ∧ 603 < p ∧ p ≤ 603 + (603).sqrt + 3 + 3 * (2 * (603).sqrt + 3).sqrt := by
  refine ⟨607, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (603).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (603).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (603)])
  omega
private theorem exists_604 : ∃ p : ℕ, p.Prime ∧ 604 < p ∧ p ≤ 604 + (604).sqrt + 3 + 3 * (2 * (604).sqrt + 3).sqrt := by
  refine ⟨607, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (604).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (604).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (604)])
  omega
private theorem exists_605 : ∃ p : ℕ, p.Prime ∧ 605 < p ∧ p ≤ 605 + (605).sqrt + 3 + 3 * (2 * (605).sqrt + 3).sqrt := by
  refine ⟨607, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (605).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (605).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (605)])
  omega
private theorem exists_606 : ∃ p : ℕ, p.Prime ∧ 606 < p ∧ p ≤ 606 + (606).sqrt + 3 + 3 * (2 * (606).sqrt + 3).sqrt := by
  refine ⟨607, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (606).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (606).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (606)])
  omega
private theorem exists_607 : ∃ p : ℕ, p.Prime ∧ 607 < p ∧ p ≤ 607 + (607).sqrt + 3 + 3 * (2 * (607).sqrt + 3).sqrt := by
  refine ⟨613, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (607).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (607).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (607)])
  omega
private theorem exists_608 : ∃ p : ℕ, p.Prime ∧ 608 < p ∧ p ≤ 608 + (608).sqrt + 3 + 3 * (2 * (608).sqrt + 3).sqrt := by
  refine ⟨613, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (608).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (608).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (608)])
  omega
private theorem exists_609 : ∃ p : ℕ, p.Prime ∧ 609 < p ∧ p ≤ 609 + (609).sqrt + 3 + 3 * (2 * (609).sqrt + 3).sqrt := by
  refine ⟨613, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (609).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (609).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (609)])
  omega
private theorem exists_610 : ∃ p : ℕ, p.Prime ∧ 610 < p ∧ p ≤ 610 + (610).sqrt + 3 + 3 * (2 * (610).sqrt + 3).sqrt := by
  refine ⟨613, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (610).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (610).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (610)])
  omega
private theorem exists_611 : ∃ p : ℕ, p.Prime ∧ 611 < p ∧ p ≤ 611 + (611).sqrt + 3 + 3 * (2 * (611).sqrt + 3).sqrt := by
  refine ⟨613, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (611).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (611).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (611)])
  omega
private theorem exists_612 : ∃ p : ℕ, p.Prime ∧ 612 < p ∧ p ≤ 612 + (612).sqrt + 3 + 3 * (2 * (612).sqrt + 3).sqrt := by
  refine ⟨613, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (612).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (612).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (612)])
  omega
private theorem exists_613 : ∃ p : ℕ, p.Prime ∧ 613 < p ∧ p ≤ 613 + (613).sqrt + 3 + 3 * (2 * (613).sqrt + 3).sqrt := by
  refine ⟨617, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (613).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (613).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (613)])
  omega
private theorem exists_614 : ∃ p : ℕ, p.Prime ∧ 614 < p ∧ p ≤ 614 + (614).sqrt + 3 + 3 * (2 * (614).sqrt + 3).sqrt := by
  refine ⟨617, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (614).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (614).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (614)])
  omega
private theorem exists_615 : ∃ p : ℕ, p.Prime ∧ 615 < p ∧ p ≤ 615 + (615).sqrt + 3 + 3 * (2 * (615).sqrt + 3).sqrt := by
  refine ⟨617, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (615).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (615).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (615)])
  omega
private theorem exists_616 : ∃ p : ℕ, p.Prime ∧ 616 < p ∧ p ≤ 616 + (616).sqrt + 3 + 3 * (2 * (616).sqrt + 3).sqrt := by
  refine ⟨617, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (616).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (616).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (616)])
  omega
private theorem exists_617 : ∃ p : ℕ, p.Prime ∧ 617 < p ∧ p ≤ 617 + (617).sqrt + 3 + 3 * (2 * (617).sqrt + 3).sqrt := by
  refine ⟨619, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (617).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (617).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (617)])
  omega
private theorem exists_618 : ∃ p : ℕ, p.Prime ∧ 618 < p ∧ p ≤ 618 + (618).sqrt + 3 + 3 * (2 * (618).sqrt + 3).sqrt := by
  refine ⟨619, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (618).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (618).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (618)])
  omega
private theorem exists_619 : ∃ p : ℕ, p.Prime ∧ 619 < p ∧ p ≤ 619 + (619).sqrt + 3 + 3 * (2 * (619).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (619).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (619).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (619)])
  omega
private theorem exists_620 : ∃ p : ℕ, p.Prime ∧ 620 < p ∧ p ≤ 620 + (620).sqrt + 3 + 3 * (2 * (620).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (620).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (620).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (620)])
  omega
private theorem exists_621 : ∃ p : ℕ, p.Prime ∧ 621 < p ∧ p ≤ 621 + (621).sqrt + 3 + 3 * (2 * (621).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (621).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (621).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (621)])
  omega
private theorem exists_622 : ∃ p : ℕ, p.Prime ∧ 622 < p ∧ p ≤ 622 + (622).sqrt + 3 + 3 * (2 * (622).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (622).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (622).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (622)])
  omega
private theorem exists_623 : ∃ p : ℕ, p.Prime ∧ 623 < p ∧ p ≤ 623 + (623).sqrt + 3 + 3 * (2 * (623).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (623).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (623).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (623)])
  omega
private theorem exists_624 : ∃ p : ℕ, p.Prime ∧ 624 < p ∧ p ≤ 624 + (624).sqrt + 3 + 3 * (2 * (624).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 24 ≤ (624).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (624).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (624)])
  omega
private theorem exists_625 : ∃ p : ℕ, p.Prime ∧ 625 < p ∧ p ≤ 625 + (625).sqrt + 3 + 3 * (2 * (625).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (625).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (625).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (625)])
  omega
private theorem exists_626 : ∃ p : ℕ, p.Prime ∧ 626 < p ∧ p ≤ 626 + (626).sqrt + 3 + 3 * (2 * (626).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (626).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (626).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (626)])
  omega
private theorem exists_627 : ∃ p : ℕ, p.Prime ∧ 627 < p ∧ p ≤ 627 + (627).sqrt + 3 + 3 * (2 * (627).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (627).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (627).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (627)])
  omega
private theorem exists_628 : ∃ p : ℕ, p.Prime ∧ 628 < p ∧ p ≤ 628 + (628).sqrt + 3 + 3 * (2 * (628).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (628).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (628).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (628)])
  omega
private theorem exists_629 : ∃ p : ℕ, p.Prime ∧ 629 < p ∧ p ≤ 629 + (629).sqrt + 3 + 3 * (2 * (629).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (629).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (629).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (629)])
  omega
private theorem exists_630 : ∃ p : ℕ, p.Prime ∧ 630 < p ∧ p ≤ 630 + (630).sqrt + 3 + 3 * (2 * (630).sqrt + 3).sqrt := by
  refine ⟨631, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (630).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (630).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (630)])
  omega
private theorem exists_631 : ∃ p : ℕ, p.Prime ∧ 631 < p ∧ p ≤ 631 + (631).sqrt + 3 + 3 * (2 * (631).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (631).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (631).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (631)])
  omega
private theorem exists_632 : ∃ p : ℕ, p.Prime ∧ 632 < p ∧ p ≤ 632 + (632).sqrt + 3 + 3 * (2 * (632).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (632).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (632).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (632)])
  omega
private theorem exists_633 : ∃ p : ℕ, p.Prime ∧ 633 < p ∧ p ≤ 633 + (633).sqrt + 3 + 3 * (2 * (633).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (633).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (633).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (633)])
  omega
private theorem exists_634 : ∃ p : ℕ, p.Prime ∧ 634 < p ∧ p ≤ 634 + (634).sqrt + 3 + 3 * (2 * (634).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (634).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (634).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (634)])
  omega
private theorem exists_635 : ∃ p : ℕ, p.Prime ∧ 635 < p ∧ p ≤ 635 + (635).sqrt + 3 + 3 * (2 * (635).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (635).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (635).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (635)])
  omega
private theorem exists_636 : ∃ p : ℕ, p.Prime ∧ 636 < p ∧ p ≤ 636 + (636).sqrt + 3 + 3 * (2 * (636).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (636).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (636).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (636)])
  omega
private theorem exists_637 : ∃ p : ℕ, p.Prime ∧ 637 < p ∧ p ≤ 637 + (637).sqrt + 3 + 3 * (2 * (637).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (637).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (637).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (637)])
  omega
private theorem exists_638 : ∃ p : ℕ, p.Prime ∧ 638 < p ∧ p ≤ 638 + (638).sqrt + 3 + 3 * (2 * (638).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (638).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (638).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (638)])
  omega
private theorem exists_639 : ∃ p : ℕ, p.Prime ∧ 639 < p ∧ p ≤ 639 + (639).sqrt + 3 + 3 * (2 * (639).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (639).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (639).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (639)])
  omega
private theorem exists_640 : ∃ p : ℕ, p.Prime ∧ 640 < p ∧ p ≤ 640 + (640).sqrt + 3 + 3 * (2 * (640).sqrt + 3).sqrt := by
  refine ⟨641, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (640).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (640).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (640)])
  omega
private theorem exists_641 : ∃ p : ℕ, p.Prime ∧ 641 < p ∧ p ≤ 641 + (641).sqrt + 3 + 3 * (2 * (641).sqrt + 3).sqrt := by
  refine ⟨643, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (641).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (641).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (641)])
  omega
private theorem exists_642 : ∃ p : ℕ, p.Prime ∧ 642 < p ∧ p ≤ 642 + (642).sqrt + 3 + 3 * (2 * (642).sqrt + 3).sqrt := by
  refine ⟨643, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (642).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (642).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (642)])
  omega
private theorem exists_643 : ∃ p : ℕ, p.Prime ∧ 643 < p ∧ p ≤ 643 + (643).sqrt + 3 + 3 * (2 * (643).sqrt + 3).sqrt := by
  refine ⟨647, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (643).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (643).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (643)])
  omega
private theorem exists_644 : ∃ p : ℕ, p.Prime ∧ 644 < p ∧ p ≤ 644 + (644).sqrt + 3 + 3 * (2 * (644).sqrt + 3).sqrt := by
  refine ⟨647, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (644).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (644).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (644)])
  omega
private theorem exists_645 : ∃ p : ℕ, p.Prime ∧ 645 < p ∧ p ≤ 645 + (645).sqrt + 3 + 3 * (2 * (645).sqrt + 3).sqrt := by
  refine ⟨647, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (645).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (645).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (645)])
  omega
private theorem exists_646 : ∃ p : ℕ, p.Prime ∧ 646 < p ∧ p ≤ 646 + (646).sqrt + 3 + 3 * (2 * (646).sqrt + 3).sqrt := by
  refine ⟨647, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (646).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (646).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (646)])
  omega
private theorem exists_647 : ∃ p : ℕ, p.Prime ∧ 647 < p ∧ p ≤ 647 + (647).sqrt + 3 + 3 * (2 * (647).sqrt + 3).sqrt := by
  refine ⟨653, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (647).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (647).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (647)])
  omega
private theorem exists_648 : ∃ p : ℕ, p.Prime ∧ 648 < p ∧ p ≤ 648 + (648).sqrt + 3 + 3 * (2 * (648).sqrt + 3).sqrt := by
  refine ⟨653, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (648).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (648).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (648)])
  omega
private theorem exists_649 : ∃ p : ℕ, p.Prime ∧ 649 < p ∧ p ≤ 649 + (649).sqrt + 3 + 3 * (2 * (649).sqrt + 3).sqrt := by
  refine ⟨653, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (649).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (649).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (649)])
  omega
private theorem exists_650 : ∃ p : ℕ, p.Prime ∧ 650 < p ∧ p ≤ 650 + (650).sqrt + 3 + 3 * (2 * (650).sqrt + 3).sqrt := by
  refine ⟨653, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (650).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (650).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (650)])
  omega

private theorem block_501_525 (x : ℕ) (hlo : 501 ≤ x) (hhi : x ≤ 525) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt := by
  interval_cases x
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
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (x : ℕ) (hlo : 526 ≤ x) (hhi : x ≤ 550) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_551_575 (x : ℕ) (hlo : 551 ≤ x) (hhi : x ≤ 575) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_576_600 (x : ℕ) (hlo : 576 ≤ x) (hhi : x ≤ 600) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt := by
  interval_cases x
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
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
private theorem block_601_625 (x : ℕ) (hlo : 601 ≤ x) (hhi : x ≤ 625) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt := by
  interval_cases x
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
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (x : ℕ) (hlo : 626 ≤ x) (hhi : x ≤ 650) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt := by
  interval_cases x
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

private theorem of_range (x : ℕ) (hlo : 501 ≤ x) (hN : x ≤ 650) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt := by
  rcases Nat.lt_or_ge x 526 with h526 | h526
  · exact block_501_525 x hlo (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge x 551 with h551 | h551
  · exact block_526_550 x h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge x 576 with h576 | h576
  · exact block_551_575 x h551 (Nat.lt_succ_iff.mp h576)
  rcases Nat.lt_or_ge x 601 with h601 | h601
  · exact block_576_600 x h576 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge x 626 with h626 | h626
  · exact block_601_625 x h601 (Nat.lt_succ_iff.mp h626)
  exact block_626_650 x h626 hN

def H1 : Prop := ∀ x : ℕ, 500 < x → x ≤ 650 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt

def H2 : Prop := ∀ x : ℕ, 650 < x → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt

theorem H1_holds : H1 := by
  intro x hlo hhi
  have hl : 501 ≤ x := by omega
  exact of_range x hl hhi

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 650
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1
