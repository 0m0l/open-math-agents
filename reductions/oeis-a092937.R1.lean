import OMAStatements.S_oeis_a092937

-- Reduction oeis-a092937.R1 of A092937: Most common value of nextprime(2*k)-prevprime(2*k) = A060267(k) for 4 <= 2*k <= 10^n.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The target asks for a selection a(n) of the smallest most frequent gap around the even numbers
-- up to 10^n that is eventually a multiple of 6 and tends to infinity. Three independent parts:
-- H1 (elementary): for every n > 0 the smallest most frequent gap exists. The gap count is a
--   natural valued function that attains a positive maximum, and its maximizers have a least
--   element. Nothing about the size of the gap is said here.
-- H2 (open): for every bound N, eventually every most frequent gap is at least N.
-- H3 (open): eventually every most frequent gap is divisible by 6.
-- main selects, by choice, the gap supplied by H1 for each n > 0 (and 0 for n = 0, outside the
-- claim) and reads the two eventual properties off the selected gap.

open OMA.S_oeis_a092937
open Filter

namespace OMA.R_oeis_a092937_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ d : ℕ, IsMostFrequent n d

def H2 : Prop := ∀ N : ℕ, ∀ᶠ n in atTop, ∀ d : ℕ, IsMostFrequent n d → N ≤ d

def H3 : Prop := ∀ᶠ n in atTop, ∀ d : ℕ, IsMostFrequent n d → 6 ∣ d

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a092937.main := by
  intro h1 h2 h3
  have hpos : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
  have ex : ∀ n : ℕ, ∃ d : ℕ, 0 < n → IsMostFrequent n d := fun n =>
    ⟨if hn : 0 < n then Classical.choose (h1 n hn) else 0, fun hn => by
      rw [dif_pos hn]
      exact Classical.choose_spec (h1 n hn)⟩
  have hdiv : ∀ᶠ n in atTop, 6 ∣ Classical.choose (ex n) := by
    filter_upwards [h3, hpos] with n hn hp
    exact hn _ (Classical.choose_spec (ex n) hp)
  have htend : Filter.Tendsto (fun n => Classical.choose (ex n)) Filter.atTop Filter.atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hN : ∀ᶠ n in atTop, N ≤ Classical.choose (ex n) := by
      filter_upwards [h2 N, hpos] with n hn hp
      exact hn _ (Classical.choose_spec (ex n) hp)
    exact eventually_atTop.1 hN
  exact ⟨fun n => Classical.choose (ex n), fun n hn => Classical.choose_spec (ex n) hn, hdiv, htend⟩

end OMA.R_oeis_a092937_R1
