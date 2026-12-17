import OMAReductions.R_oeis_a152484_R1
import Mathlib.Tactic.Simproc.Factors

/-! Each of `1, 3, 5, 7, 9, 11, 17, 33` is odd and is not `a + b` with `a` an even semiprime and
`b` an odd semiprime: for every split `n = a + (n - a)` one of the four conditions fails, decided
by parity or by computing `Nat.primeFactorsList` (simproc `Nat.primeFactorsList_ofNat`). -/

open OMA.S_oeis_a152484 in
theorem OMA.solution : OMA.R_oeis_a152484_R1.H1 := by
  unfold OMA.R_oeis_a152484_R1.H1
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, ?_⟩
    rintro ⟨a, b, hae, ha, hbo, hb, hab⟩
    have hale : a ≤ 33 := by omega
    have hb' := Nat.eq_sub_of_add_eq' hab.symm
    subst hb'
    interval_cases a
  all_goals
    first
    | exact absurd hae (by decide)
    | exact absurd hbo (by decide)
    | (simp [IsSemiprime] at ha; done)
    | simp [IsSemiprime] at hb
