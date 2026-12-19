import OMAStatements.S_oeis_a337497

/-!
A337497. Separate bases where the units digit suffices from bases
requiring a higher digit. H1 is an effective divisor bound independent
of the digit condition. At large counts, a failure would have to
come almost entirely from the second class.
-/
namespace OMA.R_oeis_a337497_R1
open OMA.S_oeis_a337497 Real Finset

def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → 2000 ≤ log (log n) →
    (k : ℝ) ≤ log n ^ (sqrt 2 * log n) →
    ((Nat.divisors (k+1)).card : ℝ) ≤ exp (0.995 * log n)

def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → cnt k = n →
    (log (log n) < 2000 ∨
      (n : ℝ) ≤ exp (0.995 * log n) +
        (((Icc 2 (k+1)).filter fun b =>
          b - 1 ∈ Nat.digits b k ∧ ¬ b ∣ k+1).card : ℝ)) →
    log n ^ (sqrt 2 * log n) < (k : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337497.main := by
  intro divisor rest n hn k hk
  by_contra! h
  apply h.not_gt
  apply rest n k hn hk
  by_cases small : log (log n) < 2000
  · exact Or.inl small
  right
  have est := divisor n k hn (le_of_not_gt small) h
  let S := (Icc 2 (k+1)).filter fun b => b - 1 ∈ Nat.digits b k
  have sub : (S.filter fun b => b ∣ k+1) ⊆ Nat.divisors (k+1) :=
    fun _ hb => Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2,by omega⟩
  have split := card_filter_add_card_filter_not (s:=S) (fun b => b ∣ k+1)
  have he : S.card = n := hk
  conv_lhs => rw [← he,← split,Nat.cast_add]
  apply add_le_add (le_trans (Nat.cast_le.mpr (card_le_card sub)) est)
  unfold S
  rw [filter_filter]

end OMA.R_oeis_a337497_R1
