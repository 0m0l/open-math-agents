import OMAStatements.S_oeis_a281508

/- Explicit counterexample: two widely separated copies of the listed seed,
`(10^119 + 1) * 1999291987030606810`. The 261 reverse-and-add steps are replayed
by a Boolean checker whose match forces each iterate to a numeral. -/
open OMA.S_oeis_a281508

def go : ℕ → ℕ → Bool
  | 0, n => reverseDigits n == n
  | d + 1, n =>
    match n + reverseDigits n with
    | 0 => false
    | m + 1 => reverseDigits n != n && go d (m + 1)

theorem go_sound : ∀ d n, go d n = true → reaches d n
  | 0, n, h => by simpa [go, reaches] using h
  | d + 1, n, h => by
    unfold go at h
    split at h
    · cases h
    · next m e =>
      rw [Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨h.1, e ▸ go_sound d _ h.2⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281508.main) := fun h =>
  h ((10 ^ 119 + 1) * 1999291987030606810) (by norm_num) (go_sound _ _ (by decide +kernel))
