import OMAReductions.R_oeis_a030173_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a030173_R1.H1 := by
  rintro d ⟨hd, p, q, hp, hq, hpq⟩
  refine ⟨hd, ?_⟩
  rcases Nat.even_or_odd d with he | ⟨c, hc⟩
  · exact Or.inl he
  · rcases hq.eq_two_or_odd' with rfl | ⟨a, ha⟩
    · exact Or.inr ⟨p, hp, ⟨c + 1, by omega⟩, hpq⟩
    · rcases hp.eq_two_or_odd' with h | ⟨b, hb⟩
      · have := hq.two_le
        omega
      · omega
