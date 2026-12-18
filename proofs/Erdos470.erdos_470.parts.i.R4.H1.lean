import OMAReductions.R_Erdos470_erdos_470_parts_i_R4

/-!
# Proof of Step H1 for `Erdos470.erdos_470.parts.i.R4`

If `0 < u`, `0 < v`, `u.Coprime v`, and every prime divisor of `v` strictly exceeds `B`,
then any divisor `d ∣ u * v` with `d ≤ B` is positive and shares no prime divisor with `v`
(any prime `p ∣ gcd d v` would satisfy `p ≤ d ≤ B < p`), hence `d.Coprime v` and Euclid's
lemma gives `d ∣ u`.
-/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R4.H1 := by
  intro u v B d hu hv _ hrough hdvd hdB
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos hu hv)
  have hdv_cop : d.Coprime v := by
    refine Nat.coprime_of_dvd (fun p hp hpd hpv => ?_)
    have hp_le_d : p ≤ d := Nat.le_of_dvd hd_pos hpd
    have hB_lt_p : B < p := hrough p hp hpv
    omega
  exact hdv_cop.dvd_of_dvd_mul_right hdvd
