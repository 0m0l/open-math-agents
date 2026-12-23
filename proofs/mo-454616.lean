import OMAStatements.S_mo_454616
/-- Choose `v` avoiding every preimage of a lattice point under `mul n`; lift it to `K` and take
the flat class of `cexp k`. Its gerbe is never torsion, so it is not algebraic. -/
theorem OMA.solution : type_of% @OMA.S_mo_454616.main := by
  intro K V B D C A p lattice mul pow unit exp cexp includeD flat forget compare
    henum hp hmul hpow hexp hcexp hflat hcomp
  classical
  let e : Nat → Nat → V := fun n j =>
    if h : ∃ w, mul n w = lattice j then Classical.choose h else lattice j
  obtain ⟨v, hv⟩ := henum e
  obtain ⟨k, hk⟩ := hp v
  have key : ∀ n, pow n (forget (flat (cexp k))) ≠ unit := by
    intro n hn
    rw [hflat, hcexp, hk, hpow] at hn
    obtain ⟨j, hj⟩ := hexp _ hn
    have hex : ∃ w, mul n w = lattice j := ⟨v, hj⟩
    apply hv n j
    have h1 : e n j = Classical.choose hex := dif_pos hex
    rw [h1]
    apply hmul n
    rw [Classical.choose_spec hex, hj]
  refine ⟨cexp k, key, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := hcomp a
  rw [ha] at hn
  exact key n hn
