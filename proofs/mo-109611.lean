import OMAStatements.S_mo_109611
import Mathlib

/-!
Take a prime p larger than the order of G, so p does not divide it. Any Sylow p-subgroup
is a p-group whose order divides the order of G, so its order is 1: it is trivial, hence
cyclic. Simplicity is not needed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109611.main := by
  intro G _ _ _
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (Nat.card G + 1)
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hnd : ¬ p ∣ Nat.card G := fun h => by
    have := Nat.le_of_dvd hpos h
    omega
  refine ⟨p, hp, ?_⟩
  unfold OMA.S_mo_109611.HasCyclicSylow
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  refine ⟨P, ?_⟩
  rcases P.isPGroup'.card_eq_or_dvd with h | h
  · have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp h.le
    exact isCyclic_of_subsingleton
  · exact absurd (h.trans (Subgroup.card_subgroup_dvd_card _)) hnd
