import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1.H1 := by
  rintro ⟨query, hq, h⟩
  refine ⟨query, hq, fun n b h3 h2 hb hbb => (h n b h3 h2 hb hbb).trans ?_⟩
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, pp, p3, pb, pn⟩
    exact ⟨p, pp, pn, (Nat.Prime.dvd_factorial pp).mpr pb⟩
  · rintro ⟨p, pp, pn, pf⟩
    refine ⟨p, pp, ?_, (Nat.Prime.dvd_factorial pp).mp pf, pn⟩
    have := pp.two_le
    rcases Nat.lt_or_ge p 3 with hlt | hge
    · have : p = 2 := by omega
      subst this; exact absurd pn h2
    · exact hge
