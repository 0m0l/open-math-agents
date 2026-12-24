import OMAReductions.R_oeis_a224962_R1
import Mathlib

/-
Every prime p with 500 < p <= 523 has a prime q < p such that p*q + (p + q) is prime.
The leftover is every prime p > 523.
-/

namespace OMA.R_oeis_a224962_R1_H2_R1

private theorem at_501 (hp : (501).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 501 ∧ (501 * q + (501 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_502 (hp : (502).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 502 ∧ (502 * q + (502 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_503 (hp : (503).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 503 ∧ (503 * q + (503 + q)).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩

private theorem at_504 (hp : (504).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 504 ∧ (504 * q + (504 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_505 (hp : (505).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 505 ∧ (505 * q + (505 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_506 (hp : (506).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 506 ∧ (506 * q + (506 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_507 (hp : (507).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 507 ∧ (507 * q + (507 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_508 (hp : (508).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 508 ∧ (508 * q + (508 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_509 (hp : (509).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 509 ∧ (509 * q + (509 + q)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem at_510 (hp : (510).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 510 ∧ (510 * q + (510 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_511 (hp : (511).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 511 ∧ (511 * q + (511 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_512 (hp : (512).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 512 ∧ (512 * q + (512 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_513 (hp : (513).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 513 ∧ (513 * q + (513 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_514 (hp : (514).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 514 ∧ (514 * q + (514 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_515 (hp : (515).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 515 ∧ (515 * q + (515 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_516 (hp : (516).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 516 ∧ (516 * q + (516 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_517 (hp : (517).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 517 ∧ (517 * q + (517 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_518 (hp : (518).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 518 ∧ (518 * q + (518 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_519 (hp : (519).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 519 ∧ (519 * q + (519 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_520 (hp : (520).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 520 ∧ (520 * q + (520 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_521 (hp : (521).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 521 ∧ (521 * q + (521 + q)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem at_522 (hp : (522).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 522 ∧ (522 * q + (522 + q)).Prime :=
  absurd hp (by norm_num)

private theorem at_523 (hp : (523).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < 523 ∧ (523 * q + (523 + q)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩

private theorem band (p : ℕ) (hgt : 500 < p) (hle : p ≤ 523) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (p * q + (p + q)).Prime := by
  have h0 : 501 ≤ p := Nat.succ_le_of_lt hgt
  interval_cases p
  · exact at_501 hp
  · exact at_502 hp
  · exact at_503 hp
  · exact at_504 hp
  · exact at_505 hp
  · exact at_506 hp
  · exact at_507 hp
  · exact at_508 hp
  · exact at_509 hp
  · exact at_510 hp
  · exact at_511 hp
  · exact at_512 hp
  · exact at_513 hp
  · exact at_514 hp
  · exact at_515 hp
  · exact at_516 hp
  · exact at_517 hp
  · exact at_518 hp
  · exact at_519 hp
  · exact at_520 hp
  · exact at_521 hp
  · exact at_522 hp
  · exact at_523 hp

def H1 : Prop :=
  ∀ p : ℕ, 500 < p → p ≤ 523 → p.Prime → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p * q + (p + q)).Prime

def H2 : Prop :=
  ∀ p : ℕ, 523 < p → p.Prime → ∃ q : ℕ, q.Prime ∧ q < p ∧ (p * q + (p + q)).Prime

theorem H1_holds : H1 := by
  intro p hgt hle hp
  exact band p hgt hle hp

theorem main : H1 → H2 → OMA.R_oeis_a224962_R1.H2 := by
  intro h1 h2 p hgt hp
  by_cases hle : p ≤ 523
  · exact h1 p hgt hle hp
  · exact h2 p (Nat.lt_of_not_ge hle) hp

end OMA.R_oeis_a224962_R1_H2_R1
