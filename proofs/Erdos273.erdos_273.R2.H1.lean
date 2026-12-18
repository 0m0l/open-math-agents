import OMAReductions.R_Erdos273_erdos_273_R2
import Mathlib

/-- Residues of an explicit covering system whose moduli are `(p - 1) / 2` for the primes
`p = 5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 181` (moduli `2, 3, 5, 6, 8, 9, 15, 18, 20, 30, 36, 90`,
least common multiple `360`). -/
def OMA.coverResidue (p : ℕ) : ℕ :=
  if p = 5 then 0 else if p = 7 then 1 else if p = 13 then 3 else if p = 19 then 5
  else if p = 37 then 11 else if p = 73 then 17 else if p = 17 then 3 else if p = 11 then 1
  else if p = 31 then 8 else if p = 41 then 15 else if p = 61 then 17 else 89

set_option maxRecDepth 100000 in
theorem OMA.cover_360 :
    ∀ m : ℕ, m < ({5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 181} : Finset ℕ).lcm
        (fun p => (p - 1) / 2) →
      ∃ p ∈ ({5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 181} : Finset ℕ),
        m % ((p - 1) / 2) = OMA.coverResidue p % ((p - 1) / 2) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R2.H1 := by
  refine ⟨{5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 181}, OMA.coverResidue, ⟨5, by decide⟩, ?_,
    OMA.cover_360⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num
