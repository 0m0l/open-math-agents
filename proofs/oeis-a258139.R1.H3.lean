import OMAReductions.R_oeis_a258139_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a258139_R1.H3 := by
  intro k hk
  rintro ⟨p, q, hp, hq, h⟩
  have hqd : q = 6 * k + 2 - p ^ 2 := by omega
  subst hqd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hb : p ≤ 160 := by
    by_contra hc
    push_neg at hc
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> nlinarith
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  interval_cases p <;>
  first
  | (norm_num at hp; done)
  | (norm_num at hq; done)
  | omega
