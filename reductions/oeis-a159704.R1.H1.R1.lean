import OMAReductions.R_oeis_a159704_R1
import Mathlib

/-
  Explicit prime quadruple witnesses for 5572 ≤ m ≤ 6071 of H1 of oeis-a159704.R1.
  The leftover is the same statement for m ≥ 6072.
-/

namespace OMA.R_oeis_a159704_R1_H1_R1

private theorem exists_5572 (h3 : 5572 % 3 = 1) (h5 : 3 ≤ (2 * 5572) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5572 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨457, 10687, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5573 (h3 : 5573 % 3 = 1) (h5 : 3 ≤ (2 * 5573) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5573 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5574 (h3 : 5574 % 3 = 1) (h5 : 3 ≤ (2 * 5574) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5574 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5575 (h3 : 5575 % 3 = 1) (h5 : 3 ≤ (2 * 5575) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5575 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5576 (h3 : 5576 % 3 = 1) (h5 : 3 ≤ (2 * 5576) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5576 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5577 (h3 : 5577 % 3 = 1) (h5 : 3 ≤ (2 * 5577) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5577 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5578 (h3 : 5578 % 3 = 1) (h5 : 3 ≤ (2 * 5578) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5578 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5579 (h3 : 5579 % 3 = 1) (h5 : 3 ≤ (2 * 5579) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5579 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5580 (h3 : 5580 % 3 = 1) (h5 : 3 ≤ (2 * 5580) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5580 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5581 (h3 : 5581 % 3 = 1) (h5 : 3 ≤ (2 * 5581) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5581 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5582 (h3 : 5582 % 3 = 1) (h5 : 3 ≤ (2 * 5582) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5582 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5583 (h3 : 5583 % 3 = 1) (h5 : 3 ≤ (2 * 5583) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5583 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5584 (h3 : 5584 % 3 = 1) (h5 : 3 ≤ (2 * 5584) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5584 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨439, 10729, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5585 (h3 : 5585 % 3 = 1) (h5 : 3 ≤ (2 * 5585) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5585 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5586 (h3 : 5586 % 3 = 1) (h5 : 3 ≤ (2 * 5586) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5586 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5587 (h3 : 5587 % 3 = 1) (h5 : 3 ≤ (2 * 5587) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5587 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨487, 10687, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5588 (h3 : 5588 % 3 = 1) (h5 : 3 ≤ (2 * 5588) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5588 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5589 (h3 : 5589 % 3 = 1) (h5 : 3 ≤ (2 * 5589) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5589 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5590 (h3 : 5590 % 3 = 1) (h5 : 3 ≤ (2 * 5590) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5590 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5591 (h3 : 5591 % 3 = 1) (h5 : 3 ≤ (2 * 5591) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5591 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5592 (h3 : 5592 % 3 = 1) (h5 : 3 ≤ (2 * 5592) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5592 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5593 (h3 : 5593 % 3 = 1) (h5 : 3 ≤ (2 * 5593) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5593 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5594 (h3 : 5594 % 3 = 1) (h5 : 3 ≤ (2 * 5594) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5594 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5595 (h3 : 5595 % 3 = 1) (h5 : 3 ≤ (2 * 5595) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5595 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5596 (h3 : 5596 % 3 = 1) (h5 : 3 ≤ (2 * 5596) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5596 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5597 (h3 : 5597 % 3 = 1) (h5 : 3 ≤ (2 * 5597) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5597 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5598 (h3 : 5598 % 3 = 1) (h5 : 3 ≤ (2 * 5598) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5598 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5599 (h3 : 5599 % 3 = 1) (h5 : 3 ≤ (2 * 5599) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5599 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨739, 10459, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5600 (h3 : 5600 % 3 = 1) (h5 : 3 ≤ (2 * 5600) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5600 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5601 (h3 : 5601 % 3 = 1) (h5 : 3 ≤ (2 * 5601) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5601 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5602 (h3 : 5602 % 3 = 1) (h5 : 3 ≤ (2 * 5602) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5602 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨937, 10267, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5603 (h3 : 5603 % 3 = 1) (h5 : 3 ≤ (2 * 5603) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5603 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5604 (h3 : 5604 % 3 = 1) (h5 : 3 ≤ (2 * 5604) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5604 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5605 (h3 : 5605 % 3 = 1) (h5 : 3 ≤ (2 * 5605) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5605 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5606 (h3 : 5606 % 3 = 1) (h5 : 3 ≤ (2 * 5606) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5606 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5607 (h3 : 5607 % 3 = 1) (h5 : 3 ≤ (2 * 5607) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5607 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5608 (h3 : 5608 % 3 = 1) (h5 : 3 ≤ (2 * 5608) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5608 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5609 (h3 : 5609 % 3 = 1) (h5 : 3 ≤ (2 * 5609) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5609 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5610 (h3 : 5610 % 3 = 1) (h5 : 3 ≤ (2 * 5610) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5610 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5611 (h3 : 5611 % 3 = 1) (h5 : 3 ≤ (2 * 5611) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5611 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5612 (h3 : 5612 % 3 = 1) (h5 : 3 ≤ (2 * 5612) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5612 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5613 (h3 : 5613 % 3 = 1) (h5 : 3 ≤ (2 * 5613) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5613 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5614 (h3 : 5614 % 3 = 1) (h5 : 3 ≤ (2 * 5614) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5614 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨499, 10729, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5615 (h3 : 5615 % 3 = 1) (h5 : 3 ≤ (2 * 5615) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5615 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5616 (h3 : 5616 % 3 = 1) (h5 : 3 ≤ (2 * 5616) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5616 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5617 (h3 : 5617 % 3 = 1) (h5 : 3 ≤ (2 * 5617) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5617 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨967, 10267, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5618 (h3 : 5618 % 3 = 1) (h5 : 3 ≤ (2 * 5618) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5618 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5619 (h3 : 5619 % 3 = 1) (h5 : 3 ≤ (2 * 5619) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5619 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5620 (h3 : 5620 % 3 = 1) (h5 : 3 ≤ (2 * 5620) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5620 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5621 (h3 : 5621 % 3 = 1) (h5 : 3 ≤ (2 * 5621) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5621 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5622 (h3 : 5622 % 3 = 1) (h5 : 3 ≤ (2 * 5622) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5622 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5623 (h3 : 5623 % 3 = 1) (h5 : 3 ≤ (2 * 5623) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5623 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5624 (h3 : 5624 % 3 = 1) (h5 : 3 ≤ (2 * 5624) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5624 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5625 (h3 : 5625 % 3 = 1) (h5 : 3 ≤ (2 * 5625) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5625 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5626 (h3 : 5626 % 3 = 1) (h5 : 3 ≤ (2 * 5626) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5626 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5627 (h3 : 5627 % 3 = 1) (h5 : 3 ≤ (2 * 5627) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5627 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5628 (h3 : 5628 % 3 = 1) (h5 : 3 ≤ (2 * 5628) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5628 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5629 (h3 : 5629 % 3 = 1) (h5 : 3 ≤ (2 * 5629) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5629 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨19, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5630 (h3 : 5630 % 3 = 1) (h5 : 3 ≤ (2 * 5630) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5630 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5631 (h3 : 5631 % 3 = 1) (h5 : 3 ≤ (2 * 5631) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5631 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5632 (h3 : 5632 % 3 = 1) (h5 : 3 ≤ (2 * 5632) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5632 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 11257, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5633 (h3 : 5633 % 3 = 1) (h5 : 3 ≤ (2 * 5633) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5633 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5634 (h3 : 5634 % 3 = 1) (h5 : 3 ≤ (2 * 5634) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5634 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5635 (h3 : 5635 % 3 = 1) (h5 : 3 ≤ (2 * 5635) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5635 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5636 (h3 : 5636 % 3 = 1) (h5 : 3 ≤ (2 * 5636) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5636 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5637 (h3 : 5637 % 3 = 1) (h5 : 3 ≤ (2 * 5637) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5637 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5638 (h3 : 5638 % 3 = 1) (h5 : 3 ≤ (2 * 5638) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5638 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5639 (h3 : 5639 % 3 = 1) (h5 : 3 ≤ (2 * 5639) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5639 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5640 (h3 : 5640 % 3 = 1) (h5 : 3 ≤ (2 * 5640) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5640 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5641 (h3 : 5641 % 3 = 1) (h5 : 3 ≤ (2 * 5641) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5641 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5642 (h3 : 5642 % 3 = 1) (h5 : 3 ≤ (2 * 5642) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5642 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5643 (h3 : 5643 % 3 = 1) (h5 : 3 ≤ (2 * 5643) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5643 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5644 (h3 : 5644 % 3 = 1) (h5 : 3 ≤ (2 * 5644) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5644 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨859, 10429, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5645 (h3 : 5645 % 3 = 1) (h5 : 3 ≤ (2 * 5645) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5645 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5646 (h3 : 5646 % 3 = 1) (h5 : 3 ≤ (2 * 5646) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5646 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5647 (h3 : 5647 % 3 = 1) (h5 : 3 ≤ (2 * 5647) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5647 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 11257, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5648 (h3 : 5648 % 3 = 1) (h5 : 3 ≤ (2 * 5648) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5648 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5649 (h3 : 5649 % 3 = 1) (h5 : 3 ≤ (2 * 5649) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5649 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5650 (h3 : 5650 % 3 = 1) (h5 : 3 ≤ (2 * 5650) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5650 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5651 (h3 : 5651 % 3 = 1) (h5 : 3 ≤ (2 * 5651) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5651 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5652 (h3 : 5652 % 3 = 1) (h5 : 3 ≤ (2 * 5652) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5652 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5653 (h3 : 5653 % 3 = 1) (h5 : 3 ≤ (2 * 5653) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5653 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5654 (h3 : 5654 % 3 = 1) (h5 : 3 ≤ (2 * 5654) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5654 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5655 (h3 : 5655 % 3 = 1) (h5 : 3 ≤ (2 * 5655) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5655 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5656 (h3 : 5656 % 3 = 1) (h5 : 3 ≤ (2 * 5656) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5656 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5657 (h3 : 5657 % 3 = 1) (h5 : 3 ≤ (2 * 5657) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5657 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5658 (h3 : 5658 % 3 = 1) (h5 : 3 ≤ (2 * 5658) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5658 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5659 (h3 : 5659 % 3 = 1) (h5 : 3 ≤ (2 * 5659) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5659 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨79, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5660 (h3 : 5660 % 3 = 1) (h5 : 3 ≤ (2 * 5660) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5660 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5661 (h3 : 5661 % 3 = 1) (h5 : 3 ≤ (2 * 5661) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5661 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5662 (h3 : 5662 % 3 = 1) (h5 : 3 ≤ (2 * 5662) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5662 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 11317, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5663 (h3 : 5663 % 3 = 1) (h5 : 3 ≤ (2 * 5663) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5663 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5664 (h3 : 5664 % 3 = 1) (h5 : 3 ≤ (2 * 5664) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5664 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5665 (h3 : 5665 % 3 = 1) (h5 : 3 ≤ (2 * 5665) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5665 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5666 (h3 : 5666 % 3 = 1) (h5 : 3 ≤ (2 * 5666) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5666 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5667 (h3 : 5667 % 3 = 1) (h5 : 3 ≤ (2 * 5667) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5667 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5668 (h3 : 5668 % 3 = 1) (h5 : 3 ≤ (2 * 5668) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5668 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5669 (h3 : 5669 % 3 = 1) (h5 : 3 ≤ (2 * 5669) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5669 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5670 (h3 : 5670 % 3 = 1) (h5 : 3 ≤ (2 * 5670) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5670 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5671 (h3 : 5671 % 3 = 1) (h5 : 3 ≤ (2 * 5671) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5671 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5672 (h3 : 5672 % 3 = 1) (h5 : 3 ≤ (2 * 5672) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5672 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5673 (h3 : 5673 % 3 = 1) (h5 : 3 ≤ (2 * 5673) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5673 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5674 (h3 : 5674 % 3 = 1) (h5 : 3 ≤ (2 * 5674) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5674 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨109, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5675 (h3 : 5675 % 3 = 1) (h5 : 3 ≤ (2 * 5675) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5675 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5676 (h3 : 5676 % 3 = 1) (h5 : 3 ≤ (2 * 5676) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5676 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5677 (h3 : 5677 % 3 = 1) (h5 : 3 ≤ (2 * 5677) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5677 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 11317, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5678 (h3 : 5678 % 3 = 1) (h5 : 3 ≤ (2 * 5678) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5678 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5679 (h3 : 5679 % 3 = 1) (h5 : 3 ≤ (2 * 5679) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5679 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5680 (h3 : 5680 % 3 = 1) (h5 : 3 ≤ (2 * 5680) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5680 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5681 (h3 : 5681 % 3 = 1) (h5 : 3 ≤ (2 * 5681) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5681 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5682 (h3 : 5682 % 3 = 1) (h5 : 3 ≤ (2 * 5682) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5682 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5683 (h3 : 5683 % 3 = 1) (h5 : 3 ≤ (2 * 5683) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5683 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5684 (h3 : 5684 % 3 = 1) (h5 : 3 ≤ (2 * 5684) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5684 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5685 (h3 : 5685 % 3 = 1) (h5 : 3 ≤ (2 * 5685) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5685 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5686 (h3 : 5686 % 3 = 1) (h5 : 3 ≤ (2 * 5686) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5686 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5687 (h3 : 5687 % 3 = 1) (h5 : 3 ≤ (2 * 5687) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5687 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5688 (h3 : 5688 % 3 = 1) (h5 : 3 ≤ (2 * 5688) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5688 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5689 (h3 : 5689 % 3 = 1) (h5 : 3 ≤ (2 * 5689) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5689 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1279, 10099, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5690 (h3 : 5690 % 3 = 1) (h5 : 3 ≤ (2 * 5690) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5690 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5691 (h3 : 5691 % 3 = 1) (h5 : 3 ≤ (2 * 5691) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5691 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5692 (h3 : 5692 % 3 = 1) (h5 : 3 ≤ (2 * 5692) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5692 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨67, 11317, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5693 (h3 : 5693 % 3 = 1) (h5 : 3 ≤ (2 * 5693) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5693 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5694 (h3 : 5694 % 3 = 1) (h5 : 3 ≤ (2 * 5694) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5694 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5695 (h3 : 5695 % 3 = 1) (h5 : 3 ≤ (2 * 5695) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5695 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5696 (h3 : 5696 % 3 = 1) (h5 : 3 ≤ (2 * 5696) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5696 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5697 (h3 : 5697 % 3 = 1) (h5 : 3 ≤ (2 * 5697) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5697 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5698 (h3 : 5698 % 3 = 1) (h5 : 3 ≤ (2 * 5698) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5698 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5699 (h3 : 5699 % 3 = 1) (h5 : 3 ≤ (2 * 5699) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5699 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5700 (h3 : 5700 % 3 = 1) (h5 : 3 ≤ (2 * 5700) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5700 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5701 (h3 : 5701 % 3 = 1) (h5 : 3 ≤ (2 * 5701) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5701 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5702 (h3 : 5702 % 3 = 1) (h5 : 3 ≤ (2 * 5702) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5702 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5703 (h3 : 5703 % 3 = 1) (h5 : 3 ≤ (2 * 5703) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5703 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5704 (h3 : 5704 % 3 = 1) (h5 : 3 ≤ (2 * 5704) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5704 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1579, 9829, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5705 (h3 : 5705 % 3 = 1) (h5 : 3 ≤ (2 * 5705) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5705 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5706 (h3 : 5706 % 3 = 1) (h5 : 3 ≤ (2 * 5706) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5706 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5707 (h3 : 5707 % 3 = 1) (h5 : 3 ≤ (2 * 5707) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5707 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨97, 11317, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5708 (h3 : 5708 % 3 = 1) (h5 : 3 ≤ (2 * 5708) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5708 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5709 (h3 : 5709 % 3 = 1) (h5 : 3 ≤ (2 * 5709) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5709 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5710 (h3 : 5710 % 3 = 1) (h5 : 3 ≤ (2 * 5710) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5710 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5711 (h3 : 5711 % 3 = 1) (h5 : 3 ≤ (2 * 5711) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5711 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5712 (h3 : 5712 % 3 = 1) (h5 : 3 ≤ (2 * 5712) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5712 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5713 (h3 : 5713 % 3 = 1) (h5 : 3 ≤ (2 * 5713) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5713 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5714 (h3 : 5714 % 3 = 1) (h5 : 3 ≤ (2 * 5714) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5714 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5715 (h3 : 5715 % 3 = 1) (h5 : 3 ≤ (2 * 5715) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5715 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5716 (h3 : 5716 % 3 = 1) (h5 : 3 ≤ (2 * 5716) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5716 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5717 (h3 : 5717 % 3 = 1) (h5 : 3 ≤ (2 * 5717) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5717 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5718 (h3 : 5718 % 3 = 1) (h5 : 3 ≤ (2 * 5718) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5718 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5719 (h3 : 5719 % 3 = 1) (h5 : 3 ≤ (2 * 5719) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5719 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1009, 10429, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5720 (h3 : 5720 % 3 = 1) (h5 : 3 ≤ (2 * 5720) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5720 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5721 (h3 : 5721 % 3 = 1) (h5 : 3 ≤ (2 * 5721) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5721 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5722 (h3 : 5722 % 3 = 1) (h5 : 3 ≤ (2 * 5722) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5722 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨127, 11317, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5723 (h3 : 5723 % 3 = 1) (h5 : 3 ≤ (2 * 5723) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5723 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5724 (h3 : 5724 % 3 = 1) (h5 : 3 ≤ (2 * 5724) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5724 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5725 (h3 : 5725 % 3 = 1) (h5 : 3 ≤ (2 * 5725) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5725 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5726 (h3 : 5726 % 3 = 1) (h5 : 3 ≤ (2 * 5726) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5726 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5727 (h3 : 5727 % 3 = 1) (h5 : 3 ≤ (2 * 5727) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5727 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5728 (h3 : 5728 % 3 = 1) (h5 : 3 ≤ (2 * 5728) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5728 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5729 (h3 : 5729 % 3 = 1) (h5 : 3 ≤ (2 * 5729) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5729 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5730 (h3 : 5730 % 3 = 1) (h5 : 3 ≤ (2 * 5730) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5730 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5731 (h3 : 5731 % 3 = 1) (h5 : 3 ≤ (2 * 5731) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5731 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5732 (h3 : 5732 % 3 = 1) (h5 : 3 ≤ (2 * 5732) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5732 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5733 (h3 : 5733 % 3 = 1) (h5 : 3 ≤ (2 * 5733) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5733 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5734 (h3 : 5734 % 3 = 1) (h5 : 3 ≤ (2 * 5734) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5734 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨229, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5735 (h3 : 5735 % 3 = 1) (h5 : 3 ≤ (2 * 5735) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5735 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5736 (h3 : 5736 % 3 = 1) (h5 : 3 ≤ (2 * 5736) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5736 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5737 (h3 : 5737 % 3 = 1) (h5 : 3 ≤ (2 * 5737) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5737 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 11467, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5738 (h3 : 5738 % 3 = 1) (h5 : 3 ≤ (2 * 5738) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5738 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5739 (h3 : 5739 % 3 = 1) (h5 : 3 ≤ (2 * 5739) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5739 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5740 (h3 : 5740 % 3 = 1) (h5 : 3 ≤ (2 * 5740) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5740 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5741 (h3 : 5741 % 3 = 1) (h5 : 3 ≤ (2 * 5741) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5741 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5742 (h3 : 5742 % 3 = 1) (h5 : 3 ≤ (2 * 5742) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5742 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5743 (h3 : 5743 % 3 = 1) (h5 : 3 ≤ (2 * 5743) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5743 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5744 (h3 : 5744 % 3 = 1) (h5 : 3 ≤ (2 * 5744) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5744 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5745 (h3 : 5745 % 3 = 1) (h5 : 3 ≤ (2 * 5745) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5745 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5746 (h3 : 5746 % 3 = 1) (h5 : 3 ≤ (2 * 5746) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5746 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5747 (h3 : 5747 % 3 = 1) (h5 : 3 ≤ (2 * 5747) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5747 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5748 (h3 : 5748 % 3 = 1) (h5 : 3 ≤ (2 * 5748) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5748 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5749 (h3 : 5749 % 3 = 1) (h5 : 3 ≤ (2 * 5749) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5749 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨769, 10729, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5750 (h3 : 5750 % 3 = 1) (h5 : 3 ≤ (2 * 5750) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5750 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5751 (h3 : 5751 % 3 = 1) (h5 : 3 ≤ (2 * 5751) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5751 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5752 (h3 : 5752 % 3 = 1) (h5 : 3 ≤ (2 * 5752) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5752 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 11467, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5753 (h3 : 5753 % 3 = 1) (h5 : 3 ≤ (2 * 5753) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5753 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5754 (h3 : 5754 % 3 = 1) (h5 : 3 ≤ (2 * 5754) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5754 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5755 (h3 : 5755 % 3 = 1) (h5 : 3 ≤ (2 * 5755) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5755 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5756 (h3 : 5756 % 3 = 1) (h5 : 3 ≤ (2 * 5756) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5756 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5757 (h3 : 5757 % 3 = 1) (h5 : 3 ≤ (2 * 5757) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5757 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5758 (h3 : 5758 % 3 = 1) (h5 : 3 ≤ (2 * 5758) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5758 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5759 (h3 : 5759 % 3 = 1) (h5 : 3 ≤ (2 * 5759) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5759 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5760 (h3 : 5760 % 3 = 1) (h5 : 3 ≤ (2 * 5760) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5760 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5761 (h3 : 5761 % 3 = 1) (h5 : 3 ≤ (2 * 5761) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5761 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5762 (h3 : 5762 % 3 = 1) (h5 : 3 ≤ (2 * 5762) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5762 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5763 (h3 : 5763 % 3 = 1) (h5 : 3 ≤ (2 * 5763) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5763 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5764 (h3 : 5764 % 3 = 1) (h5 : 3 ≤ (2 * 5764) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5764 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1429, 10099, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5765 (h3 : 5765 % 3 = 1) (h5 : 3 ≤ (2 * 5765) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5765 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5766 (h3 : 5766 % 3 = 1) (h5 : 3 ≤ (2 * 5766) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5766 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5767 (h3 : 5767 % 3 = 1) (h5 : 3 ≤ (2 * 5767) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5767 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨67, 11467, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5768 (h3 : 5768 % 3 = 1) (h5 : 3 ≤ (2 * 5768) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5768 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5769 (h3 : 5769 % 3 = 1) (h5 : 3 ≤ (2 * 5769) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5769 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5770 (h3 : 5770 % 3 = 1) (h5 : 3 ≤ (2 * 5770) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5770 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5771 (h3 : 5771 % 3 = 1) (h5 : 3 ≤ (2 * 5771) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5771 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5772 (h3 : 5772 % 3 = 1) (h5 : 3 ≤ (2 * 5772) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5772 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5773 (h3 : 5773 % 3 = 1) (h5 : 3 ≤ (2 * 5773) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5773 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5774 (h3 : 5774 % 3 = 1) (h5 : 3 ≤ (2 * 5774) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5774 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5775 (h3 : 5775 % 3 = 1) (h5 : 3 ≤ (2 * 5775) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5775 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5776 (h3 : 5776 % 3 = 1) (h5 : 3 ≤ (2 * 5776) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5776 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5777 (h3 : 5777 % 3 = 1) (h5 : 3 ≤ (2 * 5777) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5777 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5778 (h3 : 5778 % 3 = 1) (h5 : 3 ≤ (2 * 5778) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5778 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5779 (h3 : 5779 % 3 = 1) (h5 : 3 ≤ (2 * 5779) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5779 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨2239, 9319, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5780 (h3 : 5780 % 3 = 1) (h5 : 3 ≤ (2 * 5780) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5780 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5781 (h3 : 5781 % 3 = 1) (h5 : 3 ≤ (2 * 5781) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5781 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5782 (h3 : 5782 % 3 = 1) (h5 : 3 ≤ (2 * 5782) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5782 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨97, 11467, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5783 (h3 : 5783 % 3 = 1) (h5 : 3 ≤ (2 * 5783) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5783 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5784 (h3 : 5784 % 3 = 1) (h5 : 3 ≤ (2 * 5784) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5784 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5785 (h3 : 5785 % 3 = 1) (h5 : 3 ≤ (2 * 5785) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5785 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5786 (h3 : 5786 % 3 = 1) (h5 : 3 ≤ (2 * 5786) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5786 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5787 (h3 : 5787 % 3 = 1) (h5 : 3 ≤ (2 * 5787) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5787 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5788 (h3 : 5788 % 3 = 1) (h5 : 3 ≤ (2 * 5788) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5788 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5789 (h3 : 5789 % 3 = 1) (h5 : 3 ≤ (2 * 5789) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5789 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5790 (h3 : 5790 % 3 = 1) (h5 : 3 ≤ (2 * 5790) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5790 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5791 (h3 : 5791 % 3 = 1) (h5 : 3 ≤ (2 * 5791) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5791 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5792 (h3 : 5792 % 3 = 1) (h5 : 3 ≤ (2 * 5792) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5792 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5793 (h3 : 5793 % 3 = 1) (h5 : 3 ≤ (2 * 5793) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5793 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5794 (h3 : 5794 % 3 = 1) (h5 : 3 ≤ (2 * 5794) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5794 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨349, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5795 (h3 : 5795 % 3 = 1) (h5 : 3 ≤ (2 * 5795) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5795 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5796 (h3 : 5796 % 3 = 1) (h5 : 3 ≤ (2 * 5796) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5796 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5797 (h3 : 5797 % 3 = 1) (h5 : 3 ≤ (2 * 5797) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5797 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨127, 11467, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5798 (h3 : 5798 % 3 = 1) (h5 : 3 ≤ (2 * 5798) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5798 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5799 (h3 : 5799 % 3 = 1) (h5 : 3 ≤ (2 * 5799) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5799 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5800 (h3 : 5800 % 3 = 1) (h5 : 3 ≤ (2 * 5800) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5800 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5801 (h3 : 5801 % 3 = 1) (h5 : 3 ≤ (2 * 5801) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5801 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5802 (h3 : 5802 % 3 = 1) (h5 : 3 ≤ (2 * 5802) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5802 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5803 (h3 : 5803 % 3 = 1) (h5 : 3 ≤ (2 * 5803) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5803 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5804 (h3 : 5804 % 3 = 1) (h5 : 3 ≤ (2 * 5804) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5804 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5805 (h3 : 5805 % 3 = 1) (h5 : 3 ≤ (2 * 5805) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5805 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5806 (h3 : 5806 % 3 = 1) (h5 : 3 ≤ (2 * 5806) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5806 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5807 (h3 : 5807 % 3 = 1) (h5 : 3 ≤ (2 * 5807) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5807 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5808 (h3 : 5808 % 3 = 1) (h5 : 3 ≤ (2 * 5808) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5808 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5809 (h3 : 5809 % 3 = 1) (h5 : 3 ≤ (2 * 5809) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5809 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨379, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5810 (h3 : 5810 % 3 = 1) (h5 : 3 ≤ (2 * 5810) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5810 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5811 (h3 : 5811 % 3 = 1) (h5 : 3 ≤ (2 * 5811) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5811 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5812 (h3 : 5812 % 3 = 1) (h5 : 3 ≤ (2 * 5812) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5812 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 11617, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5813 (h3 : 5813 % 3 = 1) (h5 : 3 ≤ (2 * 5813) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5813 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5814 (h3 : 5814 % 3 = 1) (h5 : 3 ≤ (2 * 5814) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5814 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5815 (h3 : 5815 % 3 = 1) (h5 : 3 ≤ (2 * 5815) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5815 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5816 (h3 : 5816 % 3 = 1) (h5 : 3 ≤ (2 * 5816) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5816 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5817 (h3 : 5817 % 3 = 1) (h5 : 3 ≤ (2 * 5817) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5817 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5818 (h3 : 5818 % 3 = 1) (h5 : 3 ≤ (2 * 5818) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5818 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5819 (h3 : 5819 % 3 = 1) (h5 : 3 ≤ (2 * 5819) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5819 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5820 (h3 : 5820 % 3 = 1) (h5 : 3 ≤ (2 * 5820) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5820 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5821 (h3 : 5821 % 3 = 1) (h5 : 3 ≤ (2 * 5821) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5821 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5822 (h3 : 5822 % 3 = 1) (h5 : 3 ≤ (2 * 5822) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5822 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5823 (h3 : 5823 % 3 = 1) (h5 : 3 ≤ (2 * 5823) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5823 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5824 (h3 : 5824 % 3 = 1) (h5 : 3 ≤ (2 * 5824) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5824 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1489, 10159, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5825 (h3 : 5825 % 3 = 1) (h5 : 3 ≤ (2 * 5825) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5825 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5826 (h3 : 5826 % 3 = 1) (h5 : 3 ≤ (2 * 5826) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5826 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5827 (h3 : 5827 % 3 = 1) (h5 : 3 ≤ (2 * 5827) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5827 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 11617, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5828 (h3 : 5828 % 3 = 1) (h5 : 3 ≤ (2 * 5828) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5828 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5829 (h3 : 5829 % 3 = 1) (h5 : 3 ≤ (2 * 5829) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5829 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5830 (h3 : 5830 % 3 = 1) (h5 : 3 ≤ (2 * 5830) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5830 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5831 (h3 : 5831 % 3 = 1) (h5 : 3 ≤ (2 * 5831) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5831 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5832 (h3 : 5832 % 3 = 1) (h5 : 3 ≤ (2 * 5832) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5832 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5833 (h3 : 5833 % 3 = 1) (h5 : 3 ≤ (2 * 5833) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5833 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5834 (h3 : 5834 % 3 = 1) (h5 : 3 ≤ (2 * 5834) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5834 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5835 (h3 : 5835 % 3 = 1) (h5 : 3 ≤ (2 * 5835) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5835 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5836 (h3 : 5836 % 3 = 1) (h5 : 3 ≤ (2 * 5836) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5836 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5837 (h3 : 5837 % 3 = 1) (h5 : 3 ≤ (2 * 5837) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5837 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5838 (h3 : 5838 % 3 = 1) (h5 : 3 ≤ (2 * 5838) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5838 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5839 (h3 : 5839 % 3 = 1) (h5 : 3 ≤ (2 * 5839) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5839 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨439, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5840 (h3 : 5840 % 3 = 1) (h5 : 3 ≤ (2 * 5840) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5840 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5841 (h3 : 5841 % 3 = 1) (h5 : 3 ≤ (2 * 5841) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5841 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5842 (h3 : 5842 % 3 = 1) (h5 : 3 ≤ (2 * 5842) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5842 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 11677, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5843 (h3 : 5843 % 3 = 1) (h5 : 3 ≤ (2 * 5843) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5843 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5844 (h3 : 5844 % 3 = 1) (h5 : 3 ≤ (2 * 5844) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5844 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5845 (h3 : 5845 % 3 = 1) (h5 : 3 ≤ (2 * 5845) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5845 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5846 (h3 : 5846 % 3 = 1) (h5 : 3 ≤ (2 * 5846) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5846 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5847 (h3 : 5847 % 3 = 1) (h5 : 3 ≤ (2 * 5847) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5847 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5848 (h3 : 5848 % 3 = 1) (h5 : 3 ≤ (2 * 5848) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5848 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5849 (h3 : 5849 % 3 = 1) (h5 : 3 ≤ (2 * 5849) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5849 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5850 (h3 : 5850 % 3 = 1) (h5 : 3 ≤ (2 * 5850) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5850 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5851 (h3 : 5851 % 3 = 1) (h5 : 3 ≤ (2 * 5851) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5851 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5852 (h3 : 5852 % 3 = 1) (h5 : 3 ≤ (2 * 5852) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5852 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5853 (h3 : 5853 % 3 = 1) (h5 : 3 ≤ (2 * 5853) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5853 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5854 (h3 : 5854 % 3 = 1) (h5 : 3 ≤ (2 * 5854) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5854 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1279, 10429, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5855 (h3 : 5855 % 3 = 1) (h5 : 3 ≤ (2 * 5855) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5855 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5856 (h3 : 5856 % 3 = 1) (h5 : 3 ≤ (2 * 5856) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5856 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5857 (h3 : 5857 % 3 = 1) (h5 : 3 ≤ (2 * 5857) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5857 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 11677, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5858 (h3 : 5858 % 3 = 1) (h5 : 3 ≤ (2 * 5858) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5858 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5859 (h3 : 5859 % 3 = 1) (h5 : 3 ≤ (2 * 5859) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5859 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5860 (h3 : 5860 % 3 = 1) (h5 : 3 ≤ (2 * 5860) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5860 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5861 (h3 : 5861 % 3 = 1) (h5 : 3 ≤ (2 * 5861) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5861 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5862 (h3 : 5862 % 3 = 1) (h5 : 3 ≤ (2 * 5862) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5862 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5863 (h3 : 5863 % 3 = 1) (h5 : 3 ≤ (2 * 5863) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5863 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5864 (h3 : 5864 % 3 = 1) (h5 : 3 ≤ (2 * 5864) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5864 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5865 (h3 : 5865 % 3 = 1) (h5 : 3 ≤ (2 * 5865) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5865 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5866 (h3 : 5866 % 3 = 1) (h5 : 3 ≤ (2 * 5866) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5866 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5867 (h3 : 5867 % 3 = 1) (h5 : 3 ≤ (2 * 5867) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5867 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5868 (h3 : 5868 % 3 = 1) (h5 : 3 ≤ (2 * 5868) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5868 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5869 (h3 : 5869 % 3 = 1) (h5 : 3 ≤ (2 * 5869) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5869 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨499, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5870 (h3 : 5870 % 3 = 1) (h5 : 3 ≤ (2 * 5870) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5870 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5871 (h3 : 5871 % 3 = 1) (h5 : 3 ≤ (2 * 5871) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5871 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5872 (h3 : 5872 % 3 = 1) (h5 : 3 ≤ (2 * 5872) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5872 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨67, 11677, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5873 (h3 : 5873 % 3 = 1) (h5 : 3 ≤ (2 * 5873) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5873 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5874 (h3 : 5874 % 3 = 1) (h5 : 3 ≤ (2 * 5874) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5874 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5875 (h3 : 5875 % 3 = 1) (h5 : 3 ≤ (2 * 5875) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5875 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5876 (h3 : 5876 % 3 = 1) (h5 : 3 ≤ (2 * 5876) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5876 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5877 (h3 : 5877 % 3 = 1) (h5 : 3 ≤ (2 * 5877) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5877 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5878 (h3 : 5878 % 3 = 1) (h5 : 3 ≤ (2 * 5878) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5878 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5879 (h3 : 5879 % 3 = 1) (h5 : 3 ≤ (2 * 5879) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5879 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5880 (h3 : 5880 % 3 = 1) (h5 : 3 ≤ (2 * 5880) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5880 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5881 (h3 : 5881 % 3 = 1) (h5 : 3 ≤ (2 * 5881) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5881 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5882 (h3 : 5882 % 3 = 1) (h5 : 3 ≤ (2 * 5882) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5882 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5883 (h3 : 5883 % 3 = 1) (h5 : 3 ≤ (2 * 5883) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5883 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5884 (h3 : 5884 % 3 = 1) (h5 : 3 ≤ (2 * 5884) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5884 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1609, 10159, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5885 (h3 : 5885 % 3 = 1) (h5 : 3 ≤ (2 * 5885) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5885 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5886 (h3 : 5886 % 3 = 1) (h5 : 3 ≤ (2 * 5886) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5886 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5887 (h3 : 5887 % 3 = 1) (h5 : 3 ≤ (2 * 5887) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5887 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨97, 11677, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5888 (h3 : 5888 % 3 = 1) (h5 : 3 ≤ (2 * 5888) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5888 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5889 (h3 : 5889 % 3 = 1) (h5 : 3 ≤ (2 * 5889) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5889 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5890 (h3 : 5890 % 3 = 1) (h5 : 3 ≤ (2 * 5890) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5890 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5891 (h3 : 5891 % 3 = 1) (h5 : 3 ≤ (2 * 5891) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5891 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5892 (h3 : 5892 % 3 = 1) (h5 : 3 ≤ (2 * 5892) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5892 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5893 (h3 : 5893 % 3 = 1) (h5 : 3 ≤ (2 * 5893) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5893 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5894 (h3 : 5894 % 3 = 1) (h5 : 3 ≤ (2 * 5894) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5894 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5895 (h3 : 5895 % 3 = 1) (h5 : 3 ≤ (2 * 5895) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5895 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5896 (h3 : 5896 % 3 = 1) (h5 : 3 ≤ (2 * 5896) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5896 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5897 (h3 : 5897 % 3 = 1) (h5 : 3 ≤ (2 * 5897) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5897 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5898 (h3 : 5898 % 3 = 1) (h5 : 3 ≤ (2 * 5898) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5898 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5899 (h3 : 5899 % 3 = 1) (h5 : 3 ≤ (2 * 5899) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5899 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨19, 11779, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5900 (h3 : 5900 % 3 = 1) (h5 : 3 ≤ (2 * 5900) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5900 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5901 (h3 : 5901 % 3 = 1) (h5 : 3 ≤ (2 * 5901) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5901 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5902 (h3 : 5902 % 3 = 1) (h5 : 3 ≤ (2 * 5902) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5902 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨127, 11677, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5903 (h3 : 5903 % 3 = 1) (h5 : 3 ≤ (2 * 5903) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5903 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5904 (h3 : 5904 % 3 = 1) (h5 : 3 ≤ (2 * 5904) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5904 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5905 (h3 : 5905 % 3 = 1) (h5 : 3 ≤ (2 * 5905) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5905 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5906 (h3 : 5906 % 3 = 1) (h5 : 3 ≤ (2 * 5906) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5906 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5907 (h3 : 5907 % 3 = 1) (h5 : 3 ≤ (2 * 5907) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5907 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5908 (h3 : 5908 % 3 = 1) (h5 : 3 ≤ (2 * 5908) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5908 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5909 (h3 : 5909 % 3 = 1) (h5 : 3 ≤ (2 * 5909) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5909 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5910 (h3 : 5910 % 3 = 1) (h5 : 3 ≤ (2 * 5910) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5910 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5911 (h3 : 5911 % 3 = 1) (h5 : 3 ≤ (2 * 5911) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5911 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5912 (h3 : 5912 % 3 = 1) (h5 : 3 ≤ (2 * 5912) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5912 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5913 (h3 : 5913 % 3 = 1) (h5 : 3 ≤ (2 * 5913) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5913 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5914 (h3 : 5914 % 3 = 1) (h5 : 3 ≤ (2 * 5914) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5914 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1999, 9829, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5915 (h3 : 5915 % 3 = 1) (h5 : 3 ≤ (2 * 5915) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5915 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5916 (h3 : 5916 % 3 = 1) (h5 : 3 ≤ (2 * 5916) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5916 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5917 (h3 : 5917 % 3 = 1) (h5 : 3 ≤ (2 * 5917) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5917 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 11827, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5918 (h3 : 5918 % 3 = 1) (h5 : 3 ≤ (2 * 5918) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5918 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5919 (h3 : 5919 % 3 = 1) (h5 : 3 ≤ (2 * 5919) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5919 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5920 (h3 : 5920 % 3 = 1) (h5 : 3 ≤ (2 * 5920) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5920 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5921 (h3 : 5921 % 3 = 1) (h5 : 3 ≤ (2 * 5921) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5921 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5922 (h3 : 5922 % 3 = 1) (h5 : 3 ≤ (2 * 5922) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5922 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5923 (h3 : 5923 % 3 = 1) (h5 : 3 ≤ (2 * 5923) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5923 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5924 (h3 : 5924 % 3 = 1) (h5 : 3 ≤ (2 * 5924) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5924 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5925 (h3 : 5925 % 3 = 1) (h5 : 3 ≤ (2 * 5925) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5925 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5926 (h3 : 5926 % 3 = 1) (h5 : 3 ≤ (2 * 5926) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5926 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5927 (h3 : 5927 % 3 = 1) (h5 : 3 ≤ (2 * 5927) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5927 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5928 (h3 : 5928 % 3 = 1) (h5 : 3 ≤ (2 * 5928) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5928 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5929 (h3 : 5929 % 3 = 1) (h5 : 3 ≤ (2 * 5929) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5929 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨79, 11779, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5930 (h3 : 5930 % 3 = 1) (h5 : 3 ≤ (2 * 5930) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5930 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5931 (h3 : 5931 % 3 = 1) (h5 : 3 ≤ (2 * 5931) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5931 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5932 (h3 : 5932 % 3 = 1) (h5 : 3 ≤ (2 * 5932) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5932 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 11827, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5933 (h3 : 5933 % 3 = 1) (h5 : 3 ≤ (2 * 5933) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5933 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5934 (h3 : 5934 % 3 = 1) (h5 : 3 ≤ (2 * 5934) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5934 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5935 (h3 : 5935 % 3 = 1) (h5 : 3 ≤ (2 * 5935) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5935 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5936 (h3 : 5936 % 3 = 1) (h5 : 3 ≤ (2 * 5936) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5936 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5937 (h3 : 5937 % 3 = 1) (h5 : 3 ≤ (2 * 5937) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5937 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5938 (h3 : 5938 % 3 = 1) (h5 : 3 ≤ (2 * 5938) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5938 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5939 (h3 : 5939 % 3 = 1) (h5 : 3 ≤ (2 * 5939) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5939 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5940 (h3 : 5940 % 3 = 1) (h5 : 3 ≤ (2 * 5940) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5940 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5941 (h3 : 5941 % 3 = 1) (h5 : 3 ≤ (2 * 5941) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5941 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5942 (h3 : 5942 % 3 = 1) (h5 : 3 ≤ (2 * 5942) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5942 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5943 (h3 : 5943 % 3 = 1) (h5 : 3 ≤ (2 * 5943) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5943 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5944 (h3 : 5944 % 3 = 1) (h5 : 3 ≤ (2 * 5944) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5944 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨109, 11779, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5945 (h3 : 5945 % 3 = 1) (h5 : 3 ≤ (2 * 5945) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5945 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5946 (h3 : 5946 % 3 = 1) (h5 : 3 ≤ (2 * 5946) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5946 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5947 (h3 : 5947 % 3 = 1) (h5 : 3 ≤ (2 * 5947) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5947 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨67, 11827, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5948 (h3 : 5948 % 3 = 1) (h5 : 3 ≤ (2 * 5948) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5948 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5949 (h3 : 5949 % 3 = 1) (h5 : 3 ≤ (2 * 5949) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5949 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5950 (h3 : 5950 % 3 = 1) (h5 : 3 ≤ (2 * 5950) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5950 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5951 (h3 : 5951 % 3 = 1) (h5 : 3 ≤ (2 * 5951) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5951 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5952 (h3 : 5952 % 3 = 1) (h5 : 3 ≤ (2 * 5952) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5952 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5953 (h3 : 5953 % 3 = 1) (h5 : 3 ≤ (2 * 5953) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5953 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5954 (h3 : 5954 % 3 = 1) (h5 : 3 ≤ (2 * 5954) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5954 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5955 (h3 : 5955 % 3 = 1) (h5 : 3 ≤ (2 * 5955) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5955 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5956 (h3 : 5956 % 3 = 1) (h5 : 3 ≤ (2 * 5956) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5956 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5957 (h3 : 5957 % 3 = 1) (h5 : 3 ≤ (2 * 5957) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5957 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5958 (h3 : 5958 % 3 = 1) (h5 : 3 ≤ (2 * 5958) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5958 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5959 (h3 : 5959 % 3 = 1) (h5 : 3 ≤ (2 * 5959) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5959 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1489, 10429, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5960 (h3 : 5960 % 3 = 1) (h5 : 3 ≤ (2 * 5960) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5960 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5961 (h3 : 5961 % 3 = 1) (h5 : 3 ≤ (2 * 5961) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5961 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5962 (h3 : 5962 % 3 = 1) (h5 : 3 ≤ (2 * 5962) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5962 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨97, 11827, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5963 (h3 : 5963 % 3 = 1) (h5 : 3 ≤ (2 * 5963) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5963 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5964 (h3 : 5964 % 3 = 1) (h5 : 3 ≤ (2 * 5964) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5964 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5965 (h3 : 5965 % 3 = 1) (h5 : 3 ≤ (2 * 5965) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5965 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5966 (h3 : 5966 % 3 = 1) (h5 : 3 ≤ (2 * 5966) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5966 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5967 (h3 : 5967 % 3 = 1) (h5 : 3 ≤ (2 * 5967) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5967 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5968 (h3 : 5968 % 3 = 1) (h5 : 3 ≤ (2 * 5968) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5968 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5969 (h3 : 5969 % 3 = 1) (h5 : 3 ≤ (2 * 5969) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5969 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5970 (h3 : 5970 % 3 = 1) (h5 : 3 ≤ (2 * 5970) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5970 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5971 (h3 : 5971 % 3 = 1) (h5 : 3 ≤ (2 * 5971) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5971 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5972 (h3 : 5972 % 3 = 1) (h5 : 3 ≤ (2 * 5972) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5972 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5973 (h3 : 5973 % 3 = 1) (h5 : 3 ≤ (2 * 5973) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5973 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5974 (h3 : 5974 % 3 = 1) (h5 : 3 ≤ (2 * 5974) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5974 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1489, 10459, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5975 (h3 : 5975 % 3 = 1) (h5 : 3 ≤ (2 * 5975) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5975 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5976 (h3 : 5976 % 3 = 1) (h5 : 3 ≤ (2 * 5976) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5976 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5977 (h3 : 5977 % 3 = 1) (h5 : 3 ≤ (2 * 5977) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5977 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨127, 11827, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5978 (h3 : 5978 % 3 = 1) (h5 : 3 ≤ (2 * 5978) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5978 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5979 (h3 : 5979 % 3 = 1) (h5 : 3 ≤ (2 * 5979) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5979 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5980 (h3 : 5980 % 3 = 1) (h5 : 3 ≤ (2 * 5980) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5980 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5981 (h3 : 5981 % 3 = 1) (h5 : 3 ≤ (2 * 5981) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5981 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5982 (h3 : 5982 % 3 = 1) (h5 : 3 ≤ (2 * 5982) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5982 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5983 (h3 : 5983 % 3 = 1) (h5 : 3 ≤ (2 * 5983) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5983 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5984 (h3 : 5984 % 3 = 1) (h5 : 3 ≤ (2 * 5984) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5984 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5985 (h3 : 5985 % 3 = 1) (h5 : 3 ≤ (2 * 5985) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5985 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5986 (h3 : 5986 % 3 = 1) (h5 : 3 ≤ (2 * 5986) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5986 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5987 (h3 : 5987 % 3 = 1) (h5 : 3 ≤ (2 * 5987) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5987 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5988 (h3 : 5988 % 3 = 1) (h5 : 3 ≤ (2 * 5988) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5988 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5989 (h3 : 5989 % 3 = 1) (h5 : 3 ≤ (2 * 5989) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5989 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨739, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5990 (h3 : 5990 % 3 = 1) (h5 : 3 ≤ (2 * 5990) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5990 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5991 (h3 : 5991 % 3 = 1) (h5 : 3 ≤ (2 * 5991) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5991 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5992 (h3 : 5992 % 3 = 1) (h5 : 3 ≤ (2 * 5992) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5992 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨307, 11677, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5993 (h3 : 5993 % 3 = 1) (h5 : 3 ≤ (2 * 5993) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5993 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5994 (h3 : 5994 % 3 = 1) (h5 : 3 ≤ (2 * 5994) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5994 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5995 (h3 : 5995 % 3 = 1) (h5 : 3 ≤ (2 * 5995) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5995 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5996 (h3 : 5996 % 3 = 1) (h5 : 3 ≤ (2 * 5996) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5996 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5997 (h3 : 5997 % 3 = 1) (h5 : 3 ≤ (2 * 5997) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5997 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_5998 (h3 : 5998 % 3 = 1) (h5 : 3 ≤ (2 * 5998) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5998 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_5999 (h3 : 5999 % 3 = 1) (h5 : 3 ≤ (2 * 5999) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 5999 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6000 (h3 : 6000 % 3 = 1) (h5 : 3 ≤ (2 * 6000) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6000 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6001 (h3 : 6001 % 3 = 1) (h5 : 3 ≤ (2 * 6001) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6001 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6002 (h3 : 6002 % 3 = 1) (h5 : 3 ≤ (2 * 6002) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6002 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6003 (h3 : 6003 % 3 = 1) (h5 : 3 ≤ (2 * 6003) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6003 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6004 (h3 : 6004 % 3 = 1) (h5 : 3 ≤ (2 * 6004) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6004 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨229, 11779, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6005 (h3 : 6005 % 3 = 1) (h5 : 3 ≤ (2 * 6005) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6005 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6006 (h3 : 6006 % 3 = 1) (h5 : 3 ≤ (2 * 6006) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6006 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6007 (h3 : 6007 % 3 = 1) (h5 : 3 ≤ (2 * 6007) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6007 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 12007, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6008 (h3 : 6008 % 3 = 1) (h5 : 3 ≤ (2 * 6008) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6008 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6009 (h3 : 6009 % 3 = 1) (h5 : 3 ≤ (2 * 6009) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6009 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6010 (h3 : 6010 % 3 = 1) (h5 : 3 ≤ (2 * 6010) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6010 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6011 (h3 : 6011 % 3 = 1) (h5 : 3 ≤ (2 * 6011) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6011 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6012 (h3 : 6012 % 3 = 1) (h5 : 3 ≤ (2 * 6012) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6012 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6013 (h3 : 6013 % 3 = 1) (h5 : 3 ≤ (2 * 6013) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6013 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6014 (h3 : 6014 % 3 = 1) (h5 : 3 ≤ (2 * 6014) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6014 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6015 (h3 : 6015 % 3 = 1) (h5 : 3 ≤ (2 * 6015) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6015 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6016 (h3 : 6016 % 3 = 1) (h5 : 3 ≤ (2 * 6016) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6016 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6017 (h3 : 6017 % 3 = 1) (h5 : 3 ≤ (2 * 6017) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6017 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6018 (h3 : 6018 % 3 = 1) (h5 : 3 ≤ (2 * 6018) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6018 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6019 (h3 : 6019 % 3 = 1) (h5 : 3 ≤ (2 * 6019) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6019 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1579, 10459, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6020 (h3 : 6020 % 3 = 1) (h5 : 3 ≤ (2 * 6020) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6020 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6021 (h3 : 6021 % 3 = 1) (h5 : 3 ≤ (2 * 6021) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6021 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6022 (h3 : 6022 % 3 = 1) (h5 : 3 ≤ (2 * 6022) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6022 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 12037, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6023 (h3 : 6023 % 3 = 1) (h5 : 3 ≤ (2 * 6023) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6023 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6024 (h3 : 6024 % 3 = 1) (h5 : 3 ≤ (2 * 6024) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6024 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6025 (h3 : 6025 % 3 = 1) (h5 : 3 ≤ (2 * 6025) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6025 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6026 (h3 : 6026 % 3 = 1) (h5 : 3 ≤ (2 * 6026) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6026 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6027 (h3 : 6027 % 3 = 1) (h5 : 3 ≤ (2 * 6027) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6027 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6028 (h3 : 6028 % 3 = 1) (h5 : 3 ≤ (2 * 6028) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6028 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6029 (h3 : 6029 % 3 = 1) (h5 : 3 ≤ (2 * 6029) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6029 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6030 (h3 : 6030 % 3 = 1) (h5 : 3 ≤ (2 * 6030) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6030 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6031 (h3 : 6031 % 3 = 1) (h5 : 3 ≤ (2 * 6031) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6031 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6032 (h3 : 6032 % 3 = 1) (h5 : 3 ≤ (2 * 6032) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6032 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6033 (h3 : 6033 % 3 = 1) (h5 : 3 ≤ (2 * 6033) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6033 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6034 (h3 : 6034 % 3 = 1) (h5 : 3 ≤ (2 * 6034) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6034 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1609, 10459, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6035 (h3 : 6035 % 3 = 1) (h5 : 3 ≤ (2 * 6035) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6035 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6036 (h3 : 6036 % 3 = 1) (h5 : 3 ≤ (2 * 6036) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6036 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6037 (h3 : 6037 % 3 = 1) (h5 : 3 ≤ (2 * 6037) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6037 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 12037, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6038 (h3 : 6038 % 3 = 1) (h5 : 3 ≤ (2 * 6038) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6038 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6039 (h3 : 6039 % 3 = 1) (h5 : 3 ≤ (2 * 6039) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6039 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6040 (h3 : 6040 % 3 = 1) (h5 : 3 ≤ (2 * 6040) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6040 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6041 (h3 : 6041 % 3 = 1) (h5 : 3 ≤ (2 * 6041) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6041 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6042 (h3 : 6042 % 3 = 1) (h5 : 3 ≤ (2 * 6042) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6042 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6043 (h3 : 6043 % 3 = 1) (h5 : 3 ≤ (2 * 6043) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6043 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6044 (h3 : 6044 % 3 = 1) (h5 : 3 ≤ (2 * 6044) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6044 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6045 (h3 : 6045 % 3 = 1) (h5 : 3 ≤ (2 * 6045) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6045 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6046 (h3 : 6046 % 3 = 1) (h5 : 3 ≤ (2 * 6046) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6046 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6047 (h3 : 6047 % 3 = 1) (h5 : 3 ≤ (2 * 6047) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6047 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6048 (h3 : 6048 % 3 = 1) (h5 : 3 ≤ (2 * 6048) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6048 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6049 (h3 : 6049 % 3 = 1) (h5 : 3 ≤ (2 * 6049) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6049 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨859, 11239, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6050 (h3 : 6050 % 3 = 1) (h5 : 3 ≤ (2 * 6050) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6050 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6051 (h3 : 6051 % 3 = 1) (h5 : 3 ≤ (2 * 6051) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6051 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6052 (h3 : 6052 % 3 = 1) (h5 : 3 ≤ (2 * 6052) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6052 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨7, 12097, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6053 (h3 : 6053 % 3 = 1) (h5 : 3 ≤ (2 * 6053) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6053 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6054 (h3 : 6054 % 3 = 1) (h5 : 3 ≤ (2 * 6054) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6054 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6055 (h3 : 6055 % 3 = 1) (h5 : 3 ≤ (2 * 6055) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6055 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6056 (h3 : 6056 % 3 = 1) (h5 : 3 ≤ (2 * 6056) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6056 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6057 (h3 : 6057 % 3 = 1) (h5 : 3 ≤ (2 * 6057) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6057 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6058 (h3 : 6058 % 3 = 1) (h5 : 3 ≤ (2 * 6058) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6058 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6059 (h3 : 6059 % 3 = 1) (h5 : 3 ≤ (2 * 6059) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6059 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6060 (h3 : 6060 % 3 = 1) (h5 : 3 ≤ (2 * 6060) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6060 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6061 (h3 : 6061 % 3 = 1) (h5 : 3 ≤ (2 * 6061) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6061 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6062 (h3 : 6062 % 3 = 1) (h5 : 3 ≤ (2 * 6062) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6062 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6063 (h3 : 6063 % 3 = 1) (h5 : 3 ≤ (2 * 6063) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6063 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6064 (h3 : 6064 % 3 = 1) (h5 : 3 ≤ (2 * 6064) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6064 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨19, 12109, by norm_num, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6065 (h3 : 6065 % 3 = 1) (h5 : 3 ≤ (2 * 6065) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6065 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6066 (h3 : 6066 % 3 = 1) (h5 : 3 ≤ (2 * 6066) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6066 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6067 (h3 : 6067 % 3 = 1) (h5 : 3 ≤ (2 * 6067) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6067 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 12097, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6068 (h3 : 6068 % 3 = 1) (h5 : 3 ≤ (2 * 6068) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6068 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6069 (h3 : 6069 % 3 = 1) (h5 : 3 ≤ (2 * 6069) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6069 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_6070 (h3 : 6070 % 3 = 1) (h5 : 3 ≤ (2 * 6070) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6070 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h5 (by norm_num)
private theorem exists_6071 (h3 : 6071 % 3 = 1) (h5 : 3 ≤ (2 * 6071) % 5) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 6071 ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  absurd h3 (by norm_num)
private theorem exists_block_5572_5591 (m : ℕ) (hlo : 5572 ≤ m) (hhi : m ≤ 5591) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5572 h3 h5
  · exact exists_5573 h3 h5
  · exact exists_5574 h3 h5
  · exact exists_5575 h3 h5
  · exact exists_5576 h3 h5
  · exact exists_5577 h3 h5
  · exact exists_5578 h3 h5
  · exact exists_5579 h3 h5
  · exact exists_5580 h3 h5
  · exact exists_5581 h3 h5
  · exact exists_5582 h3 h5
  · exact exists_5583 h3 h5
  · exact exists_5584 h3 h5
  · exact exists_5585 h3 h5
  · exact exists_5586 h3 h5
  · exact exists_5587 h3 h5
  · exact exists_5588 h3 h5
  · exact exists_5589 h3 h5
  · exact exists_5590 h3 h5
  · exact exists_5591 h3 h5
private theorem exists_block_5592_5611 (m : ℕ) (hlo : 5592 ≤ m) (hhi : m ≤ 5611) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5592 h3 h5
  · exact exists_5593 h3 h5
  · exact exists_5594 h3 h5
  · exact exists_5595 h3 h5
  · exact exists_5596 h3 h5
  · exact exists_5597 h3 h5
  · exact exists_5598 h3 h5
  · exact exists_5599 h3 h5
  · exact exists_5600 h3 h5
  · exact exists_5601 h3 h5
  · exact exists_5602 h3 h5
  · exact exists_5603 h3 h5
  · exact exists_5604 h3 h5
  · exact exists_5605 h3 h5
  · exact exists_5606 h3 h5
  · exact exists_5607 h3 h5
  · exact exists_5608 h3 h5
  · exact exists_5609 h3 h5
  · exact exists_5610 h3 h5
  · exact exists_5611 h3 h5
private theorem exists_block_5612_5631 (m : ℕ) (hlo : 5612 ≤ m) (hhi : m ≤ 5631) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5612 h3 h5
  · exact exists_5613 h3 h5
  · exact exists_5614 h3 h5
  · exact exists_5615 h3 h5
  · exact exists_5616 h3 h5
  · exact exists_5617 h3 h5
  · exact exists_5618 h3 h5
  · exact exists_5619 h3 h5
  · exact exists_5620 h3 h5
  · exact exists_5621 h3 h5
  · exact exists_5622 h3 h5
  · exact exists_5623 h3 h5
  · exact exists_5624 h3 h5
  · exact exists_5625 h3 h5
  · exact exists_5626 h3 h5
  · exact exists_5627 h3 h5
  · exact exists_5628 h3 h5
  · exact exists_5629 h3 h5
  · exact exists_5630 h3 h5
  · exact exists_5631 h3 h5
private theorem exists_block_5632_5651 (m : ℕ) (hlo : 5632 ≤ m) (hhi : m ≤ 5651) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5632 h3 h5
  · exact exists_5633 h3 h5
  · exact exists_5634 h3 h5
  · exact exists_5635 h3 h5
  · exact exists_5636 h3 h5
  · exact exists_5637 h3 h5
  · exact exists_5638 h3 h5
  · exact exists_5639 h3 h5
  · exact exists_5640 h3 h5
  · exact exists_5641 h3 h5
  · exact exists_5642 h3 h5
  · exact exists_5643 h3 h5
  · exact exists_5644 h3 h5
  · exact exists_5645 h3 h5
  · exact exists_5646 h3 h5
  · exact exists_5647 h3 h5
  · exact exists_5648 h3 h5
  · exact exists_5649 h3 h5
  · exact exists_5650 h3 h5
  · exact exists_5651 h3 h5
private theorem exists_block_5652_5671 (m : ℕ) (hlo : 5652 ≤ m) (hhi : m ≤ 5671) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5652 h3 h5
  · exact exists_5653 h3 h5
  · exact exists_5654 h3 h5
  · exact exists_5655 h3 h5
  · exact exists_5656 h3 h5
  · exact exists_5657 h3 h5
  · exact exists_5658 h3 h5
  · exact exists_5659 h3 h5
  · exact exists_5660 h3 h5
  · exact exists_5661 h3 h5
  · exact exists_5662 h3 h5
  · exact exists_5663 h3 h5
  · exact exists_5664 h3 h5
  · exact exists_5665 h3 h5
  · exact exists_5666 h3 h5
  · exact exists_5667 h3 h5
  · exact exists_5668 h3 h5
  · exact exists_5669 h3 h5
  · exact exists_5670 h3 h5
  · exact exists_5671 h3 h5
private theorem exists_block_5672_5691 (m : ℕ) (hlo : 5672 ≤ m) (hhi : m ≤ 5691) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5672 h3 h5
  · exact exists_5673 h3 h5
  · exact exists_5674 h3 h5
  · exact exists_5675 h3 h5
  · exact exists_5676 h3 h5
  · exact exists_5677 h3 h5
  · exact exists_5678 h3 h5
  · exact exists_5679 h3 h5
  · exact exists_5680 h3 h5
  · exact exists_5681 h3 h5
  · exact exists_5682 h3 h5
  · exact exists_5683 h3 h5
  · exact exists_5684 h3 h5
  · exact exists_5685 h3 h5
  · exact exists_5686 h3 h5
  · exact exists_5687 h3 h5
  · exact exists_5688 h3 h5
  · exact exists_5689 h3 h5
  · exact exists_5690 h3 h5
  · exact exists_5691 h3 h5
private theorem exists_block_5692_5711 (m : ℕ) (hlo : 5692 ≤ m) (hhi : m ≤ 5711) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5692 h3 h5
  · exact exists_5693 h3 h5
  · exact exists_5694 h3 h5
  · exact exists_5695 h3 h5
  · exact exists_5696 h3 h5
  · exact exists_5697 h3 h5
  · exact exists_5698 h3 h5
  · exact exists_5699 h3 h5
  · exact exists_5700 h3 h5
  · exact exists_5701 h3 h5
  · exact exists_5702 h3 h5
  · exact exists_5703 h3 h5
  · exact exists_5704 h3 h5
  · exact exists_5705 h3 h5
  · exact exists_5706 h3 h5
  · exact exists_5707 h3 h5
  · exact exists_5708 h3 h5
  · exact exists_5709 h3 h5
  · exact exists_5710 h3 h5
  · exact exists_5711 h3 h5
private theorem exists_block_5712_5731 (m : ℕ) (hlo : 5712 ≤ m) (hhi : m ≤ 5731) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5712 h3 h5
  · exact exists_5713 h3 h5
  · exact exists_5714 h3 h5
  · exact exists_5715 h3 h5
  · exact exists_5716 h3 h5
  · exact exists_5717 h3 h5
  · exact exists_5718 h3 h5
  · exact exists_5719 h3 h5
  · exact exists_5720 h3 h5
  · exact exists_5721 h3 h5
  · exact exists_5722 h3 h5
  · exact exists_5723 h3 h5
  · exact exists_5724 h3 h5
  · exact exists_5725 h3 h5
  · exact exists_5726 h3 h5
  · exact exists_5727 h3 h5
  · exact exists_5728 h3 h5
  · exact exists_5729 h3 h5
  · exact exists_5730 h3 h5
  · exact exists_5731 h3 h5
private theorem exists_block_5732_5751 (m : ℕ) (hlo : 5732 ≤ m) (hhi : m ≤ 5751) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5732 h3 h5
  · exact exists_5733 h3 h5
  · exact exists_5734 h3 h5
  · exact exists_5735 h3 h5
  · exact exists_5736 h3 h5
  · exact exists_5737 h3 h5
  · exact exists_5738 h3 h5
  · exact exists_5739 h3 h5
  · exact exists_5740 h3 h5
  · exact exists_5741 h3 h5
  · exact exists_5742 h3 h5
  · exact exists_5743 h3 h5
  · exact exists_5744 h3 h5
  · exact exists_5745 h3 h5
  · exact exists_5746 h3 h5
  · exact exists_5747 h3 h5
  · exact exists_5748 h3 h5
  · exact exists_5749 h3 h5
  · exact exists_5750 h3 h5
  · exact exists_5751 h3 h5
private theorem exists_block_5752_5771 (m : ℕ) (hlo : 5752 ≤ m) (hhi : m ≤ 5771) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5752 h3 h5
  · exact exists_5753 h3 h5
  · exact exists_5754 h3 h5
  · exact exists_5755 h3 h5
  · exact exists_5756 h3 h5
  · exact exists_5757 h3 h5
  · exact exists_5758 h3 h5
  · exact exists_5759 h3 h5
  · exact exists_5760 h3 h5
  · exact exists_5761 h3 h5
  · exact exists_5762 h3 h5
  · exact exists_5763 h3 h5
  · exact exists_5764 h3 h5
  · exact exists_5765 h3 h5
  · exact exists_5766 h3 h5
  · exact exists_5767 h3 h5
  · exact exists_5768 h3 h5
  · exact exists_5769 h3 h5
  · exact exists_5770 h3 h5
  · exact exists_5771 h3 h5
private theorem exists_block_5772_5791 (m : ℕ) (hlo : 5772 ≤ m) (hhi : m ≤ 5791) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5772 h3 h5
  · exact exists_5773 h3 h5
  · exact exists_5774 h3 h5
  · exact exists_5775 h3 h5
  · exact exists_5776 h3 h5
  · exact exists_5777 h3 h5
  · exact exists_5778 h3 h5
  · exact exists_5779 h3 h5
  · exact exists_5780 h3 h5
  · exact exists_5781 h3 h5
  · exact exists_5782 h3 h5
  · exact exists_5783 h3 h5
  · exact exists_5784 h3 h5
  · exact exists_5785 h3 h5
  · exact exists_5786 h3 h5
  · exact exists_5787 h3 h5
  · exact exists_5788 h3 h5
  · exact exists_5789 h3 h5
  · exact exists_5790 h3 h5
  · exact exists_5791 h3 h5
private theorem exists_block_5792_5811 (m : ℕ) (hlo : 5792 ≤ m) (hhi : m ≤ 5811) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5792 h3 h5
  · exact exists_5793 h3 h5
  · exact exists_5794 h3 h5
  · exact exists_5795 h3 h5
  · exact exists_5796 h3 h5
  · exact exists_5797 h3 h5
  · exact exists_5798 h3 h5
  · exact exists_5799 h3 h5
  · exact exists_5800 h3 h5
  · exact exists_5801 h3 h5
  · exact exists_5802 h3 h5
  · exact exists_5803 h3 h5
  · exact exists_5804 h3 h5
  · exact exists_5805 h3 h5
  · exact exists_5806 h3 h5
  · exact exists_5807 h3 h5
  · exact exists_5808 h3 h5
  · exact exists_5809 h3 h5
  · exact exists_5810 h3 h5
  · exact exists_5811 h3 h5
private theorem exists_block_5812_5831 (m : ℕ) (hlo : 5812 ≤ m) (hhi : m ≤ 5831) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5812 h3 h5
  · exact exists_5813 h3 h5
  · exact exists_5814 h3 h5
  · exact exists_5815 h3 h5
  · exact exists_5816 h3 h5
  · exact exists_5817 h3 h5
  · exact exists_5818 h3 h5
  · exact exists_5819 h3 h5
  · exact exists_5820 h3 h5
  · exact exists_5821 h3 h5
  · exact exists_5822 h3 h5
  · exact exists_5823 h3 h5
  · exact exists_5824 h3 h5
  · exact exists_5825 h3 h5
  · exact exists_5826 h3 h5
  · exact exists_5827 h3 h5
  · exact exists_5828 h3 h5
  · exact exists_5829 h3 h5
  · exact exists_5830 h3 h5
  · exact exists_5831 h3 h5
private theorem exists_block_5832_5851 (m : ℕ) (hlo : 5832 ≤ m) (hhi : m ≤ 5851) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5832 h3 h5
  · exact exists_5833 h3 h5
  · exact exists_5834 h3 h5
  · exact exists_5835 h3 h5
  · exact exists_5836 h3 h5
  · exact exists_5837 h3 h5
  · exact exists_5838 h3 h5
  · exact exists_5839 h3 h5
  · exact exists_5840 h3 h5
  · exact exists_5841 h3 h5
  · exact exists_5842 h3 h5
  · exact exists_5843 h3 h5
  · exact exists_5844 h3 h5
  · exact exists_5845 h3 h5
  · exact exists_5846 h3 h5
  · exact exists_5847 h3 h5
  · exact exists_5848 h3 h5
  · exact exists_5849 h3 h5
  · exact exists_5850 h3 h5
  · exact exists_5851 h3 h5
private theorem exists_block_5852_5871 (m : ℕ) (hlo : 5852 ≤ m) (hhi : m ≤ 5871) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5852 h3 h5
  · exact exists_5853 h3 h5
  · exact exists_5854 h3 h5
  · exact exists_5855 h3 h5
  · exact exists_5856 h3 h5
  · exact exists_5857 h3 h5
  · exact exists_5858 h3 h5
  · exact exists_5859 h3 h5
  · exact exists_5860 h3 h5
  · exact exists_5861 h3 h5
  · exact exists_5862 h3 h5
  · exact exists_5863 h3 h5
  · exact exists_5864 h3 h5
  · exact exists_5865 h3 h5
  · exact exists_5866 h3 h5
  · exact exists_5867 h3 h5
  · exact exists_5868 h3 h5
  · exact exists_5869 h3 h5
  · exact exists_5870 h3 h5
  · exact exists_5871 h3 h5
private theorem exists_block_5872_5891 (m : ℕ) (hlo : 5872 ≤ m) (hhi : m ≤ 5891) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5872 h3 h5
  · exact exists_5873 h3 h5
  · exact exists_5874 h3 h5
  · exact exists_5875 h3 h5
  · exact exists_5876 h3 h5
  · exact exists_5877 h3 h5
  · exact exists_5878 h3 h5
  · exact exists_5879 h3 h5
  · exact exists_5880 h3 h5
  · exact exists_5881 h3 h5
  · exact exists_5882 h3 h5
  · exact exists_5883 h3 h5
  · exact exists_5884 h3 h5
  · exact exists_5885 h3 h5
  · exact exists_5886 h3 h5
  · exact exists_5887 h3 h5
  · exact exists_5888 h3 h5
  · exact exists_5889 h3 h5
  · exact exists_5890 h3 h5
  · exact exists_5891 h3 h5
private theorem exists_block_5892_5911 (m : ℕ) (hlo : 5892 ≤ m) (hhi : m ≤ 5911) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5892 h3 h5
  · exact exists_5893 h3 h5
  · exact exists_5894 h3 h5
  · exact exists_5895 h3 h5
  · exact exists_5896 h3 h5
  · exact exists_5897 h3 h5
  · exact exists_5898 h3 h5
  · exact exists_5899 h3 h5
  · exact exists_5900 h3 h5
  · exact exists_5901 h3 h5
  · exact exists_5902 h3 h5
  · exact exists_5903 h3 h5
  · exact exists_5904 h3 h5
  · exact exists_5905 h3 h5
  · exact exists_5906 h3 h5
  · exact exists_5907 h3 h5
  · exact exists_5908 h3 h5
  · exact exists_5909 h3 h5
  · exact exists_5910 h3 h5
  · exact exists_5911 h3 h5
private theorem exists_block_5912_5931 (m : ℕ) (hlo : 5912 ≤ m) (hhi : m ≤ 5931) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5912 h3 h5
  · exact exists_5913 h3 h5
  · exact exists_5914 h3 h5
  · exact exists_5915 h3 h5
  · exact exists_5916 h3 h5
  · exact exists_5917 h3 h5
  · exact exists_5918 h3 h5
  · exact exists_5919 h3 h5
  · exact exists_5920 h3 h5
  · exact exists_5921 h3 h5
  · exact exists_5922 h3 h5
  · exact exists_5923 h3 h5
  · exact exists_5924 h3 h5
  · exact exists_5925 h3 h5
  · exact exists_5926 h3 h5
  · exact exists_5927 h3 h5
  · exact exists_5928 h3 h5
  · exact exists_5929 h3 h5
  · exact exists_5930 h3 h5
  · exact exists_5931 h3 h5
private theorem exists_block_5932_5951 (m : ℕ) (hlo : 5932 ≤ m) (hhi : m ≤ 5951) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5932 h3 h5
  · exact exists_5933 h3 h5
  · exact exists_5934 h3 h5
  · exact exists_5935 h3 h5
  · exact exists_5936 h3 h5
  · exact exists_5937 h3 h5
  · exact exists_5938 h3 h5
  · exact exists_5939 h3 h5
  · exact exists_5940 h3 h5
  · exact exists_5941 h3 h5
  · exact exists_5942 h3 h5
  · exact exists_5943 h3 h5
  · exact exists_5944 h3 h5
  · exact exists_5945 h3 h5
  · exact exists_5946 h3 h5
  · exact exists_5947 h3 h5
  · exact exists_5948 h3 h5
  · exact exists_5949 h3 h5
  · exact exists_5950 h3 h5
  · exact exists_5951 h3 h5
private theorem exists_block_5952_5971 (m : ℕ) (hlo : 5952 ≤ m) (hhi : m ≤ 5971) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5952 h3 h5
  · exact exists_5953 h3 h5
  · exact exists_5954 h3 h5
  · exact exists_5955 h3 h5
  · exact exists_5956 h3 h5
  · exact exists_5957 h3 h5
  · exact exists_5958 h3 h5
  · exact exists_5959 h3 h5
  · exact exists_5960 h3 h5
  · exact exists_5961 h3 h5
  · exact exists_5962 h3 h5
  · exact exists_5963 h3 h5
  · exact exists_5964 h3 h5
  · exact exists_5965 h3 h5
  · exact exists_5966 h3 h5
  · exact exists_5967 h3 h5
  · exact exists_5968 h3 h5
  · exact exists_5969 h3 h5
  · exact exists_5970 h3 h5
  · exact exists_5971 h3 h5
private theorem exists_block_5972_5991 (m : ℕ) (hlo : 5972 ≤ m) (hhi : m ≤ 5991) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5972 h3 h5
  · exact exists_5973 h3 h5
  · exact exists_5974 h3 h5
  · exact exists_5975 h3 h5
  · exact exists_5976 h3 h5
  · exact exists_5977 h3 h5
  · exact exists_5978 h3 h5
  · exact exists_5979 h3 h5
  · exact exists_5980 h3 h5
  · exact exists_5981 h3 h5
  · exact exists_5982 h3 h5
  · exact exists_5983 h3 h5
  · exact exists_5984 h3 h5
  · exact exists_5985 h3 h5
  · exact exists_5986 h3 h5
  · exact exists_5987 h3 h5
  · exact exists_5988 h3 h5
  · exact exists_5989 h3 h5
  · exact exists_5990 h3 h5
  · exact exists_5991 h3 h5
private theorem exists_block_5992_6011 (m : ℕ) (hlo : 5992 ≤ m) (hhi : m ≤ 6011) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_5992 h3 h5
  · exact exists_5993 h3 h5
  · exact exists_5994 h3 h5
  · exact exists_5995 h3 h5
  · exact exists_5996 h3 h5
  · exact exists_5997 h3 h5
  · exact exists_5998 h3 h5
  · exact exists_5999 h3 h5
  · exact exists_6000 h3 h5
  · exact exists_6001 h3 h5
  · exact exists_6002 h3 h5
  · exact exists_6003 h3 h5
  · exact exists_6004 h3 h5
  · exact exists_6005 h3 h5
  · exact exists_6006 h3 h5
  · exact exists_6007 h3 h5
  · exact exists_6008 h3 h5
  · exact exists_6009 h3 h5
  · exact exists_6010 h3 h5
  · exact exists_6011 h3 h5
private theorem exists_block_6012_6031 (m : ℕ) (hlo : 6012 ≤ m) (hhi : m ≤ 6031) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_6012 h3 h5
  · exact exists_6013 h3 h5
  · exact exists_6014 h3 h5
  · exact exists_6015 h3 h5
  · exact exists_6016 h3 h5
  · exact exists_6017 h3 h5
  · exact exists_6018 h3 h5
  · exact exists_6019 h3 h5
  · exact exists_6020 h3 h5
  · exact exists_6021 h3 h5
  · exact exists_6022 h3 h5
  · exact exists_6023 h3 h5
  · exact exists_6024 h3 h5
  · exact exists_6025 h3 h5
  · exact exists_6026 h3 h5
  · exact exists_6027 h3 h5
  · exact exists_6028 h3 h5
  · exact exists_6029 h3 h5
  · exact exists_6030 h3 h5
  · exact exists_6031 h3 h5
private theorem exists_block_6032_6051 (m : ℕ) (hlo : 6032 ≤ m) (hhi : m ≤ 6051) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_6032 h3 h5
  · exact exists_6033 h3 h5
  · exact exists_6034 h3 h5
  · exact exists_6035 h3 h5
  · exact exists_6036 h3 h5
  · exact exists_6037 h3 h5
  · exact exists_6038 h3 h5
  · exact exists_6039 h3 h5
  · exact exists_6040 h3 h5
  · exact exists_6041 h3 h5
  · exact exists_6042 h3 h5
  · exact exists_6043 h3 h5
  · exact exists_6044 h3 h5
  · exact exists_6045 h3 h5
  · exact exists_6046 h3 h5
  · exact exists_6047 h3 h5
  · exact exists_6048 h3 h5
  · exact exists_6049 h3 h5
  · exact exists_6050 h3 h5
  · exact exists_6051 h3 h5
private theorem exists_block_6052_6071 (m : ℕ) (hlo : 6052 ≤ m) (hhi : m ≤ 6071) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_6052 h3 h5
  · exact exists_6053 h3 h5
  · exact exists_6054 h3 h5
  · exact exists_6055 h3 h5
  · exact exists_6056 h3 h5
  · exact exists_6057 h3 h5
  · exact exists_6058 h3 h5
  · exact exists_6059 h3 h5
  · exact exists_6060 h3 h5
  · exact exists_6061 h3 h5
  · exact exists_6062 h3 h5
  · exact exists_6063 h3 h5
  · exact exists_6064 h3 h5
  · exact exists_6065 h3 h5
  · exact exists_6066 h3 h5
  · exact exists_6067 h3 h5
  · exact exists_6068 h3 h5
  · exact exists_6069 h3 h5
  · exact exists_6070 h3 h5
  · exact exists_6071 h3 h5

private theorem exists_of_range (m : ℕ) (hlo : 5572 ≤ m) (hN : m ≤ 6071) (h3 : m % 3 = 1) (h5 : 3 ≤ (2 * m) % 5) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  rcases Nat.lt_or_ge m 5592 with h5592 | h5592
  · exact exists_block_5572_5591 m hlo (Nat.lt_succ_iff.mp h5592) h3 h5
  rcases Nat.lt_or_ge m 5612 with h5612 | h5612
  · exact exists_block_5592_5611 m h5592 (Nat.lt_succ_iff.mp h5612) h3 h5
  rcases Nat.lt_or_ge m 5632 with h5632 | h5632
  · exact exists_block_5612_5631 m h5612 (Nat.lt_succ_iff.mp h5632) h3 h5
  rcases Nat.lt_or_ge m 5652 with h5652 | h5652
  · exact exists_block_5632_5651 m h5632 (Nat.lt_succ_iff.mp h5652) h3 h5
  rcases Nat.lt_or_ge m 5672 with h5672 | h5672
  · exact exists_block_5652_5671 m h5652 (Nat.lt_succ_iff.mp h5672) h3 h5
  rcases Nat.lt_or_ge m 5692 with h5692 | h5692
  · exact exists_block_5672_5691 m h5672 (Nat.lt_succ_iff.mp h5692) h3 h5
  rcases Nat.lt_or_ge m 5712 with h5712 | h5712
  · exact exists_block_5692_5711 m h5692 (Nat.lt_succ_iff.mp h5712) h3 h5
  rcases Nat.lt_or_ge m 5732 with h5732 | h5732
  · exact exists_block_5712_5731 m h5712 (Nat.lt_succ_iff.mp h5732) h3 h5
  rcases Nat.lt_or_ge m 5752 with h5752 | h5752
  · exact exists_block_5732_5751 m h5732 (Nat.lt_succ_iff.mp h5752) h3 h5
  rcases Nat.lt_or_ge m 5772 with h5772 | h5772
  · exact exists_block_5752_5771 m h5752 (Nat.lt_succ_iff.mp h5772) h3 h5
  rcases Nat.lt_or_ge m 5792 with h5792 | h5792
  · exact exists_block_5772_5791 m h5772 (Nat.lt_succ_iff.mp h5792) h3 h5
  rcases Nat.lt_or_ge m 5812 with h5812 | h5812
  · exact exists_block_5792_5811 m h5792 (Nat.lt_succ_iff.mp h5812) h3 h5
  rcases Nat.lt_or_ge m 5832 with h5832 | h5832
  · exact exists_block_5812_5831 m h5812 (Nat.lt_succ_iff.mp h5832) h3 h5
  rcases Nat.lt_or_ge m 5852 with h5852 | h5852
  · exact exists_block_5832_5851 m h5832 (Nat.lt_succ_iff.mp h5852) h3 h5
  rcases Nat.lt_or_ge m 5872 with h5872 | h5872
  · exact exists_block_5852_5871 m h5852 (Nat.lt_succ_iff.mp h5872) h3 h5
  rcases Nat.lt_or_ge m 5892 with h5892 | h5892
  · exact exists_block_5872_5891 m h5872 (Nat.lt_succ_iff.mp h5892) h3 h5
  rcases Nat.lt_or_ge m 5912 with h5912 | h5912
  · exact exists_block_5892_5911 m h5892 (Nat.lt_succ_iff.mp h5912) h3 h5
  rcases Nat.lt_or_ge m 5932 with h5932 | h5932
  · exact exists_block_5912_5931 m h5912 (Nat.lt_succ_iff.mp h5932) h3 h5
  rcases Nat.lt_or_ge m 5952 with h5952 | h5952
  · exact exists_block_5932_5951 m h5932 (Nat.lt_succ_iff.mp h5952) h3 h5
  rcases Nat.lt_or_ge m 5972 with h5972 | h5972
  · exact exists_block_5952_5971 m h5952 (Nat.lt_succ_iff.mp h5972) h3 h5
  rcases Nat.lt_or_ge m 5992 with h5992 | h5992
  · exact exists_block_5972_5991 m h5972 (Nat.lt_succ_iff.mp h5992) h3 h5
  rcases Nat.lt_or_ge m 6012 with h6012 | h6012
  · exact exists_block_5992_6011 m h5992 (Nat.lt_succ_iff.mp h6012) h3 h5
  rcases Nat.lt_or_ge m 6032 with h6032 | h6032
  · exact exists_block_6012_6031 m h6012 (Nat.lt_succ_iff.mp h6032) h3 h5
  rcases Nat.lt_or_ge m 6052 with h6052 | h6052
  · exact exists_block_6032_6051 m h6032 (Nat.lt_succ_iff.mp h6052) h3 h5
  exact exists_block_6052_6071 m h6052 hN h3 h5

def H1 : Prop :=
  ∀ m : ℕ, 5572 ≤ m → m ≤ 6071 → m % 3 = 1 → 3 ≤ (2 * m) % 5 → ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

def H2 : Prop :=
  ∀ m : ℕ, 6072 ≤ m → m % 3 = 1 → 3 ≤ (2 * m) % 5 → ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h3 h5
  exact exists_of_range m hlo hhi h3 h5

theorem main : H1 → H2 → OMA.R_oeis_a159704_R1.H1 := by
  intro h1 h2 m hlo h3 h5
  rcases Nat.lt_or_ge 6071 m with h | h
  · exact h2 m h h3 h5
  · exact h1 m hlo h h3 h5

end OMA.R_oeis_a159704_R1_H1_R1
