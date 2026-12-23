import OMAReductions.R_oeis_a273045_R1

/-
  Every Fibonacci number F(n) with 14 < n ≤ 40 is shown not to have
  nondecreasing decimal digits, by evaluating F(n).  Together with the
  bound F(n) ≤ F(14)=377 for n ≤ 14, this settles the conjecture on
  that initial range.  The remaining indices are split into a finite
  mid-range and an unbounded tail.
-/

namespace OMA.R_oeis_a273045_R1_H2_R1

private theorem fib_fourteen : Nat.fib 14 = 377 := by decide +kernel

private theorem fib_le_fourteen {n : ℕ} (hn : n ≤ 14) : Nat.fib n ≤ 377 := by
  have hmono : Nat.fib n ≤ Nat.fib 14 := Nat.fib_mono hn
  exact hmono.trans fib_fourteen.le

private theorem fib_15 : Nat.fib 15 = 610 := by decide +kernel

private theorem not_digits_15 :
    ¬ ((Nat.digits 10 (Nat.fib 15)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_15]
  decide +kernel

private theorem fib_16 : Nat.fib 16 = 987 := by decide +kernel

private theorem not_digits_16 :
    ¬ ((Nat.digits 10 (Nat.fib 16)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_16]
  decide +kernel

private theorem fib_17 : Nat.fib 17 = 1597 := by decide +kernel

private theorem not_digits_17 :
    ¬ ((Nat.digits 10 (Nat.fib 17)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_17]
  decide +kernel

private theorem fib_18 : Nat.fib 18 = 2584 := by decide +kernel

private theorem not_digits_18 :
    ¬ ((Nat.digits 10 (Nat.fib 18)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_18]
  decide +kernel

private theorem fib_19 : Nat.fib 19 = 4181 := by decide +kernel

private theorem not_digits_19 :
    ¬ ((Nat.digits 10 (Nat.fib 19)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_19]
  decide +kernel

private theorem fib_20 : Nat.fib 20 = 6765 := by decide +kernel

private theorem not_digits_20 :
    ¬ ((Nat.digits 10 (Nat.fib 20)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_20]
  decide +kernel

private theorem fib_21 : Nat.fib 21 = 10946 := by decide +kernel

private theorem not_digits_21 :
    ¬ ((Nat.digits 10 (Nat.fib 21)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_21]
  decide +kernel

private theorem fib_22 : Nat.fib 22 = 17711 := by decide +kernel

private theorem not_digits_22 :
    ¬ ((Nat.digits 10 (Nat.fib 22)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_22]
  decide +kernel

private theorem fib_23 : Nat.fib 23 = 28657 := by decide +kernel

private theorem not_digits_23 :
    ¬ ((Nat.digits 10 (Nat.fib 23)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_23]
  decide +kernel

private theorem fib_24 : Nat.fib 24 = 46368 := by decide +kernel

private theorem not_digits_24 :
    ¬ ((Nat.digits 10 (Nat.fib 24)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_24]
  decide +kernel

private theorem fib_25 : Nat.fib 25 = 75025 := by decide +kernel

private theorem not_digits_25 :
    ¬ ((Nat.digits 10 (Nat.fib 25)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_25]
  decide +kernel

private theorem fib_26 : Nat.fib 26 = 121393 := by decide +kernel

private theorem not_digits_26 :
    ¬ ((Nat.digits 10 (Nat.fib 26)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_26]
  decide +kernel

private theorem fib_27 : Nat.fib 27 = 196418 := by decide +kernel

private theorem not_digits_27 :
    ¬ ((Nat.digits 10 (Nat.fib 27)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_27]
  decide +kernel

private theorem fib_28 : Nat.fib 28 = 317811 := by decide +kernel

private theorem not_digits_28 :
    ¬ ((Nat.digits 10 (Nat.fib 28)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_28]
  decide +kernel

private theorem fib_29 : Nat.fib 29 = 514229 := by decide +kernel

private theorem not_digits_29 :
    ¬ ((Nat.digits 10 (Nat.fib 29)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_29]
  decide +kernel

private theorem fib_30 : Nat.fib 30 = 832040 := by decide +kernel

private theorem not_digits_30 :
    ¬ ((Nat.digits 10 (Nat.fib 30)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_30]
  decide +kernel

private theorem fib_31 : Nat.fib 31 = 1346269 := by decide +kernel

private theorem not_digits_31 :
    ¬ ((Nat.digits 10 (Nat.fib 31)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_31]
  decide +kernel

private theorem fib_32 : Nat.fib 32 = 2178309 := by decide +kernel

private theorem not_digits_32 :
    ¬ ((Nat.digits 10 (Nat.fib 32)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_32]
  decide +kernel

private theorem fib_33 : Nat.fib 33 = 3524578 := by decide +kernel

private theorem not_digits_33 :
    ¬ ((Nat.digits 10 (Nat.fib 33)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_33]
  decide +kernel

private theorem fib_34 : Nat.fib 34 = 5702887 := by decide +kernel

private theorem not_digits_34 :
    ¬ ((Nat.digits 10 (Nat.fib 34)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_34]
  decide +kernel

private theorem fib_35 : Nat.fib 35 = 9227465 := by decide +kernel

private theorem not_digits_35 :
    ¬ ((Nat.digits 10 (Nat.fib 35)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_35]
  decide +kernel

private theorem fib_36 : Nat.fib 36 = 14930352 := by decide +kernel

private theorem not_digits_36 :
    ¬ ((Nat.digits 10 (Nat.fib 36)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_36]
  decide +kernel

private theorem fib_37 : Nat.fib 37 = 24157817 := by decide +kernel

private theorem not_digits_37 :
    ¬ ((Nat.digits 10 (Nat.fib 37)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_37]
  decide +kernel

private theorem fib_38 : Nat.fib 38 = 39088169 := by decide +kernel

private theorem not_digits_38 :
    ¬ ((Nat.digits 10 (Nat.fib 38)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_38]
  decide +kernel

private theorem fib_39 : Nat.fib 39 = 63245986 := by decide +kernel

private theorem not_digits_39 :
    ¬ ((Nat.digits 10 (Nat.fib 39)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_39]
  decide +kernel

private theorem fib_40 : Nat.fib 40 = 102334155 := by decide +kernel

private theorem not_digits_40 :
    ¬ ((Nat.digits 10 (Nat.fib 40)).reverse.Pairwise (· ≤ ·)) := by
  rw [fib_40]
  decide +kernel

private theorem not_digits_upto_forty {n : ℕ} (hn1 : 14 < n) (hn2 : n ≤ 40) :
    ¬ ((Nat.digits 10 (Nat.fib n)).reverse.Pairwise (· ≤ ·)) := by
  interval_cases n
  · exact not_digits_15
  · exact not_digits_16
  · exact not_digits_17
  · exact not_digits_18
  · exact not_digits_19
  · exact not_digits_20
  · exact not_digits_21
  · exact not_digits_22
  · exact not_digits_23
  · exact not_digits_24
  · exact not_digits_25
  · exact not_digits_26
  · exact not_digits_27
  · exact not_digits_28
  · exact not_digits_29
  · exact not_digits_30
  · exact not_digits_31
  · exact not_digits_32
  · exact not_digits_33
  · exact not_digits_34
  · exact not_digits_35
  · exact not_digits_36
  · exact not_digits_37
  · exact not_digits_38
  · exact not_digits_39
  · exact not_digits_40

/-- Fibonacci numbers F(n) for 40 < n ≤ 100 do not have nondecreasing digits. -/
def H1 : Prop :=
  ∀ n : ℕ, 40 < n → n ≤ 100 →
    ¬ ((Nat.digits 10 (Nat.fib n)).reverse.Pairwise (· ≤ ·))

/-- Fibonacci numbers F(n) for n > 100 do not have nondecreasing digits. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ¬ ((Nat.digits 10 (Nat.fib n)).reverse.Pairwise (· ≤ ·))

theorem main : H1 → H2 → OMA.R_oeis_a273045_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨⟨n, rfl⟩, hdig⟩ := hm
  rcases Nat.lt_or_ge 14 n with hgt14 | hle14
  · rcases Nat.lt_or_ge 40 n with hgt40 | hle40
    · rcases Nat.lt_or_ge 100 n with hgt100 | hle100
      · exact (h2 n hgt100 hdig).elim
      · exact (h1 n hgt40 hle100 hdig).elim
    · exact (not_digits_upto_forty hgt14 hle40 hdig).elim
  · exact fib_le_fourteen hle14

end OMA.R_oeis_a273045_R1_H2_R1

