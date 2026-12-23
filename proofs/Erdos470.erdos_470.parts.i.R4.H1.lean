import OMAReductions.R_Erdos470_erdos_470_parts_i_R4

/-
# Proof of Step H1 for `Erdos470.erdos_470.parts.i.R4`

If `0 < u`, `0 < v`, `u.Coprime v`, and every prime divisor of `v` strictly exceeds `B`,
then any divisor `d ∣ u * v` with `d ≤ B` is positive and shares no prime divisor with `v`
(any prime `p ∣ gcd d v` would satisfy `p ≤ d ≤ B < p`), hence `d.Coprime v` and Euclid's
lemma gives `d ∣ u`.
-/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R4.H1 :=
  fun _ _ _ _ hu hv _ h hd le =>
    Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_of_dvd fun p hp a b =>
      (h p hp b).not_ge ((Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hu hv)) a).trans le)) hd
