import OMAStatements.S_mo_191071

theorem OMA.solution : type_of% @OMA.S_mo_191071.main := by
  intro h
  obtain ⟨S, hne, hcl, hcard⟩ :=
    h ℕ Unit (fun _ => 1) (fun _ x => x 0 - 1) Cardinal.mk_nat
  apply hne
  have hinf : S.Infinite := by
    intro hfin
    have hlt := hfin.lt_aleph0
    rw [hcard] at hlt
    exact lt_irrefl _ hlt
  have hpred : ∀ m ∈ S, ∀ k : ℕ, m - k ∈ S := by
    intro m hm k
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      have hk := hcl () (fun _ => m - k) (fun _ => ih)
      simpa [Nat.sub_sub] using hk
  ext n
  simp only [Set.mem_univ, iff_true]
  obtain ⟨m, hm, hnm⟩ := hinf.exists_gt n
  have hmn := hpred m hm (m - n)
  rwa [Nat.sub_sub_self hnm.le] at hmn
