import OMAStatements.S_mo_425716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425716.main := fun p hp => by
  rw [OMA.S_mo_425716.relTot, Finset.card_eq_one]
  refine ⟨1, Finset.ext fun m => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  refine ⟨fun ⟨⟨h1, h2⟩, hc⟩ => by_contra fun hne => ?_, by rintro rfl; simp [hp.one_lt.le]⟩
  have hq := Nat.minFac_prime hne
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hc
    (hq.dvd_primorial_iff.2 ((Nat.minFac_le h1).trans h2)) m.minFac_dvd)
