import OMAStatements.S_mo_331681

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_331681

section
variable {k F : Type*} [Field k]

private theorem prepend_single {n : ℕ} (a : F) (t : Tuples F n) (r : k) :
    prepend a (Finsupp.single t r) = Finsupp.single (a,t) r := by
  simp [prepend, Finsupp.lmapDomain_apply]

private theorem augment (a : F) (x : Chains k F 0) :
    boundary 0 (prepend a x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single t r =>
    cases t
    rw [prepend_single (n := 0) a PUnit.unit r]
    simp [boundary, Finsupp.lmapDomain_apply]

private theorem contract (n : ℕ) (a : F) (x : Chains k F (n+1)) :
    boundary (n+1) (prepend a x) = x - prepend a (boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single t r =>
    rw [← Finsupp.smul_single_one t r]
    simp only [map_smul]
    rw [prepend_single (n := n+1) a t (1 : k)]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, smul_sub]

private theorem square (n : ℕ) (x : Chains k F (n+2)) :
    boundary n (boundary (n+1) x) = 0 := by
  induction n with
  | zero =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single t r =>
      obtain ⟨a,t⟩ := t
      rw [← prepend_single a t r, contract, map_sub, augment, sub_self]
  | succ n ih =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single t r =>
      obtain ⟨a,t⟩ := t
      rw [← prepend_single a t r, contract, map_sub, contract, ih, map_zero, sub_zero, sub_self]
end

theorem OMA.solution : type_of% @OMA.S_mo_331681.main := by
  intro k B C _ _ _ π hπ c
  obtain ⟨b, hb⟩ := hπ c
  let a : {b : B // π b = c} := ⟨b, hb⟩
  refine ⟨fun x => ⟨prepend a x, augment a x⟩, fun n => ?_⟩
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    exact square n y
  · intro x hx
    have h : boundary n x = 0 := hx
    exact ⟨prepend a x, by rw [contract, h, map_zero, sub_zero]⟩
