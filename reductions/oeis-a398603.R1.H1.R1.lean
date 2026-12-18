import OMAReductions.R_oeis_a398603_R1

-- Reduction oeis-a398603.R1.H1.R1 of step oeis-a398603.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a398603_R1_H1_R1

open OMA.S_oeis_a398603

/-- The explicit positive-coordinate progressions from A093365 and A093366. -/
def H1 : Prop := ∀ n : ℕ, 13 ≤ n → n ≤ 37 →
  ∃ M D : ℕ,
    M = (match n with
      | 13 => 2225 | 14 => 2309 | 15 => 2393 | 16 => 2477 | 17 => 2561
      | 18 => 2645 | 19 => 2729 | 20 => 2813 | 21 => 2897 | 22 => 71633
      | 23 => 479581 | 24 => 664445 | 25 => 685697 | 26 => 1141625
      | 27 => 1184129 | 28 => 4281133 | 29 => 4344889 | 30 => 4408645
      | 31 => 25371361 | 32 => 26143825 | 33 => 33344305 | 34 => 852688273
      | 35 => 1138267241 | 36 => 3106000349 | 37 => 3131438993 | _ => 0) ∧
    D = (match n with
      | 13 => 84 | 14 => 84 | 15 => 84 | 16 => 84 | 17 => 84 | 18 => 84
      | 19 => 84 | 20 => 84 | 21 => 84 | 22 => 2772 | 23 => 21252
      | 24 => 21252 | 25 => 21252 | 26 => 42504 | 27 => 42504 | 28 => 63756
      | 29 => 63756 | 30 => 63756 | 31 => 772464 | 32 => 772464 | 33 => 825132
      | 34 => 12517428 | 35 => 25034856 | 36 => 25438644 | 37 => 25438644
      | _ => 0) ∧
    0 < D ∧ D * (n - 1) ≤ M ∧ ∀ i < n, P2 (M - D * i)

/-- No progression allowing zero coordinates has an endpoint below the
positive-coordinate progression for the same length. -/
def H2 : Prop := ∀ n m d : ℕ, 13 ≤ n → n ≤ 37 → 0 < d →
  d * (n - 1) ≤ m → (∀ i < n, P1 (m - d * i)) →
  (match n with
    | 13 => 2225 | 14 => 2309 | 15 => 2393 | 16 => 2477 | 17 => 2561
    | 18 => 2645 | 19 => 2729 | 20 => 2813 | 21 => 2897 | 22 => 71633
    | 23 => 479581 | 24 => 664445 | 25 => 685697 | 26 => 1141625
    | 27 => 1184129 | 28 => 4281133 | 29 => 4344889 | 30 => 4408645
    | 31 => 25371361 | 32 => 26143825 | 33 => 33344305 | 34 => 852688273
    | 35 => 1138267241 | 36 => 3106000349 | 37 => 3131438993 | _ => 0) ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a398603_R1.H1 := by
  intro upper lower n hn hn' m d hd hbound hp
  obtain ⟨M, D, rfl, rfl, hD, hMD, hP2⟩ := upper n hn hn'
  exact ⟨_, _, lower n m d hn hn' hd hbound hp, hD, hMD, hP2⟩

end OMA.R_oeis_a398603_R1_H1_R1
