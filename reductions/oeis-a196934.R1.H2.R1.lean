import OMAReductions.R_oeis_a196934_R1
import Mathlib

/-
Every prime p with 500 < p <= 523 is the centre of a prime progression p - 6k, p, p + 6k.
The leftover is every prime p > 523.
-/

namespace OMA.R_oeis_a196934_R1_H2_R1

private theorem at_501 (hp : (501).Prime) (h11 : 11 < 501) :
    ∃ k : ℕ, 0 < k ∧ (501 - 6 * k).Prime ∧ (501 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_502 (hp : (502).Prime) (h11 : 11 < 502) :
    ∃ k : ℕ, 0 < k ∧ (502 - 6 * k).Prime ∧ (502 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_503 (hp : (503).Prime) (h11 : 11 < 503) :
    ∃ k : ℕ, 0 < k ∧ (503 - 6 * k).Prime ∧ (503 + 6 * k).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩

private theorem at_504 (hp : (504).Prime) (h11 : 11 < 504) :
    ∃ k : ℕ, 0 < k ∧ (504 - 6 * k).Prime ∧ (504 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_505 (hp : (505).Prime) (h11 : 11 < 505) :
    ∃ k : ℕ, 0 < k ∧ (505 - 6 * k).Prime ∧ (505 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_506 (hp : (506).Prime) (h11 : 11 < 506) :
    ∃ k : ℕ, 0 < k ∧ (506 - 6 * k).Prime ∧ (506 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_507 (hp : (507).Prime) (h11 : 11 < 507) :
    ∃ k : ℕ, 0 < k ∧ (507 - 6 * k).Prime ∧ (507 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_508 (hp : (508).Prime) (h11 : 11 < 508) :
    ∃ k : ℕ, 0 < k ∧ (508 - 6 * k).Prime ∧ (508 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_509 (hp : (509).Prime) (h11 : 11 < 509) :
    ∃ k : ℕ, 0 < k ∧ (509 - 6 * k).Prime ∧ (509 + 6 * k).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩

private theorem at_510 (hp : (510).Prime) (h11 : 11 < 510) :
    ∃ k : ℕ, 0 < k ∧ (510 - 6 * k).Prime ∧ (510 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_511 (hp : (511).Prime) (h11 : 11 < 511) :
    ∃ k : ℕ, 0 < k ∧ (511 - 6 * k).Prime ∧ (511 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_512 (hp : (512).Prime) (h11 : 11 < 512) :
    ∃ k : ℕ, 0 < k ∧ (512 - 6 * k).Prime ∧ (512 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_513 (hp : (513).Prime) (h11 : 11 < 513) :
    ∃ k : ℕ, 0 < k ∧ (513 - 6 * k).Prime ∧ (513 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_514 (hp : (514).Prime) (h11 : 11 < 514) :
    ∃ k : ℕ, 0 < k ∧ (514 - 6 * k).Prime ∧ (514 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_515 (hp : (515).Prime) (h11 : 11 < 515) :
    ∃ k : ℕ, 0 < k ∧ (515 - 6 * k).Prime ∧ (515 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_516 (hp : (516).Prime) (h11 : 11 < 516) :
    ∃ k : ℕ, 0 < k ∧ (516 - 6 * k).Prime ∧ (516 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_517 (hp : (517).Prime) (h11 : 11 < 517) :
    ∃ k : ℕ, 0 < k ∧ (517 - 6 * k).Prime ∧ (517 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_518 (hp : (518).Prime) (h11 : 11 < 518) :
    ∃ k : ℕ, 0 < k ∧ (518 - 6 * k).Prime ∧ (518 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_519 (hp : (519).Prime) (h11 : 11 < 519) :
    ∃ k : ℕ, 0 < k ∧ (519 - 6 * k).Prime ∧ (519 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_520 (hp : (520).Prime) (h11 : 11 < 520) :
    ∃ k : ℕ, 0 < k ∧ (520 - 6 * k).Prime ∧ (520 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_521 (hp : (521).Prime) (h11 : 11 < 521) :
    ∃ k : ℕ, 0 < k ∧ (521 - 6 * k).Prime ∧ (521 + 6 * k).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩

private theorem at_522 (hp : (522).Prime) (h11 : 11 < 522) :
    ∃ k : ℕ, 0 < k ∧ (522 - 6 * k).Prime ∧ (522 + 6 * k).Prime :=
  absurd hp (by norm_num)

private theorem at_523 (hp : (523).Prime) (h11 : 11 < 523) :
    ∃ k : ℕ, 0 < k ∧ (523 - 6 * k).Prime ∧ (523 + 6 * k).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩

private theorem band (p : ℕ) (hgt : 500 < p) (hle : p ≤ 523) (hp : p.Prime) (h11 : 11 < p) :
    ∃ k : ℕ, 0 < k ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime := by
  have h0 : 501 ≤ p := Nat.succ_le_of_lt hgt
  interval_cases p
  · exact at_501 hp h11
  · exact at_502 hp h11
  · exact at_503 hp h11
  · exact at_504 hp h11
  · exact at_505 hp h11
  · exact at_506 hp h11
  · exact at_507 hp h11
  · exact at_508 hp h11
  · exact at_509 hp h11
  · exact at_510 hp h11
  · exact at_511 hp h11
  · exact at_512 hp h11
  · exact at_513 hp h11
  · exact at_514 hp h11
  · exact at_515 hp h11
  · exact at_516 hp h11
  · exact at_517 hp h11
  · exact at_518 hp h11
  · exact at_519 hp h11
  · exact at_520 hp h11
  · exact at_521 hp h11
  · exact at_522 hp h11
  · exact at_523 hp h11

def H1 : Prop :=
  ∀ p : ℕ, 500 < p → p ≤ 523 → p.Prime → 11 < p →
    ∃ k : ℕ, 0 < k ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime

def H2 : Prop :=
  ∀ p : ℕ, 523 < p → p.Prime → 11 < p →
    ∃ k : ℕ, 0 < k ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime

theorem H1_holds : H1 := by
  intro p hgt hle hp h11
  exact band p hgt hle hp h11

theorem main : H1 → H2 → OMA.R_oeis_a196934_R1.H2 := by
  intro h1 h2 p hgt hp h11
  by_cases hle : p ≤ 523
  · exact h1 p hgt hle hp h11
  · exact h2 p (Nat.lt_of_not_ge hle) hp h11

end OMA.R_oeis_a196934_R1_H2_R1
