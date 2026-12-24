import OMAStatements.S_mo_333068

/-!
Source: https://mathoverflow.net/questions/333068
Credit: @Kay0k1

One boundary label, finite state sum with a common first-order q-shift ratio up to state-dependent constant factors. For two sectors derive an explicit second-order recurrence without division, including vanishing ratios. No claim that general 6j sums satisfy this ansatz.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333068.main := by
  intro q a b r f g hf hg hr n
  rw [hf (n+1), hg (n+1), hf n, hg n, hr n, hr (n+1)]
  ring
