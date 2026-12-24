import OMAStatements.S_mo_378139
import Mathlib.Data.Set.Finite.Lattice

open Set

theorem OMA.solution : type_of% @OMA.S_mo_378139.main := by
  intro A hA hdis
  have pick : ∀ n, ∃ x ∈ A n, ∀ i < n, x ∉ A i := by
    intro n
    have hf : (⋃ i ∈ {j : ℕ | j < n}, A n ∩ A i).Finite :=
      (finite_lt_nat n).biUnion fun i hi => hdis n i (Nat.ne_of_gt hi)
    obtain ⟨x, hx, hout⟩ := ((hA n).sdiff hf).nonempty
    exact ⟨x, hx, fun i hi hxi =>
      hout (mem_iUnion₂.mpr ⟨i, hi, hx, hxi⟩)⟩
  choose f hf havoid using pick
  refine ⟨(range f)ᶜ, ?_, fun n h => h (hf n) ⟨n, rfl⟩⟩
  intro n
  apply ((hA n).sdiff ((finite_le_nat n).image f)).mono
  rintro x ⟨hx, hout⟩
  refine ⟨hx, ?_⟩
  rintro ⟨i, rfl⟩
  exact hout ⟨i, Nat.le_of_not_gt (fun hi => havoid i n hi hx), rfl⟩
