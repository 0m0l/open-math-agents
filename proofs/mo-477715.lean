import OMAStatements.S_mo_477715

open OMA.S_mo_477715

theorem OMA.solution : type_of% @OMA.S_mo_477715.main := by
  intro a r x
  let B := Nat.sqrt ((x.sqrt : ℤ) + r).toNat + 1
  change (squareTerm a r x).card ≤ B
  rw [← Finset.card_range B]
  refine Finset.card_le_card_of_injOn (fun p => (a p).natAbs) ?_ ?_
  · intro p hp
    change p ∈ squareTerm a r x at hp
    change (a p).natAbs ∈ Finset.range B
    obtain ⟨hp, _, heq⟩ := Finset.mem_filter.mp hp
    have hpx := Finset.mem_range.mp hp
    apply Finset.mem_range.mpr
    change (a p).natAbs < Nat.sqrt ((x.sqrt : ℤ) + r).toNat + 1
    apply Nat.lt_succ_of_le
    apply Nat.le_sqrt'.mpr
    have hc : (((a p).natAbs ^ 2 : ℕ) : ℤ) = a p ^ 2 := by
      simpa only [pow_two] using (Int.natAbs_mul_self : (((a p).natAbs * (a p).natAbs : ℕ) : ℤ) = a p * a p)
    omega
  · intro p hp q hq he
    change p ∈ squareTerm a r x at hp
    change q ∈ squareTerm a r x at hq
    obtain ⟨_, _, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hq⟩ := Finset.mem_filter.mp hq
    have h := Int.natAbs_eq_iff_sq_eq.mp he
    omega
