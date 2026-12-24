import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1
import Mathlib
-- Credit: @LordMike

/-! Cut the Hamiltonian path into the consecutive triples `f (3i), f (3i+1), f (3i+2)`; the map
`(i, j) ↦ f (3i + j)` is injective, hence a bijection by counting. -/

theorem OMA.solution :
    OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1.H1 := by
  intro V _ G k hcard hf
  obtain ⟨f, huniq, hadj⟩ := hf
  have hinj : ∀ i j : ℕ, i < Fintype.card V → j < Fintype.card V → f i = f j → i = j := by
    intro i j hi hj hij
    obtain ⟨m, _, hm⟩ := huniq (f i)
    exact (hm i ⟨hi, rfl⟩).trans (hm j ⟨hj, hij.symm⟩).symm
  let e : Fin k × Fin 3 → V := fun p => f (3 * p.1.val + p.2.val)
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have a2 := a.2
    have b2 := b.2
    have c2 := c.2
    have d2 := d.2
    have := hinj (3 * a.val + b.val) (3 * c.val + d.val) (by omega) (by omega) h
    have h1 : a.val = c.val := by omega
    have h2 : b.val = d.val := by omega
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  have hb : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simp [hcard, mul_comm]⟩
  refine ⟨Equiv.ofBijective e hb, fun i => ⟨?_, ?_⟩⟩
  · have := i.2
    exact hadj (3 * i.val + 0) (by omega)
  · have := i.2
    exact hadj (3 * i.val + 1) (by omega)
