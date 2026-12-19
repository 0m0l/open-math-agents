import OMAReductions.R_Erdos385_erdos_385_parts_ii_R2

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos385_erdos_385_parts_ii_R2.H1 := by
  intro hcore
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcore M)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hcomp, hmn, hle⟩ := hN n hn
  have hbdd : BddAbove {m + m.minFac | (m < n) (_ : m.Composite)} := by
    refine ⟨2 * n, ?_⟩
    rintro x ⟨k, hkn, hkcomp, rfl⟩
    have h1 : 0 < k := by have := hkcomp.1; omega
    have hmf : k.minFac ≤ k := Nat.minFac_le h1
    omega
  have hmem : m + m.minFac ∈ {m + m.minFac | (m < n) (_ : m.Composite)} :=
    ⟨m, hmn, hcomp, rfl⟩
  have hF_ge : m + m.minFac ≤ Erdos385.F n := le_csSup hbdd hmem
  omega
