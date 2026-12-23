import OMAStatements.S_mo_69292

open OMA.S_mo_69292

theorem OMA.solution : type_of% @OMA.S_mo_69292.main := by
  intro ι M N _ _ _ P hl g hg i j k hi hj hk
  have hsum : P.pairing i k = 2 + P.pairing i j := by
    simpa using congrArg (P.root' i) hk
  have hjneg : P.root j ≠ -P.root i := by
    intro h
    have he : P.coroot j = -P.coroot i :=
      P.coroot_eq_neg_iff.mpr (P.root_eq_neg_iff.mp h)
    have hz : P.coroot k = 0 := by rw [hk, he, add_neg_cancel]
    exact P.ne_zero' k hz
  have hlo : -1 ≤ P.pairing i j := by
    by_cases h : P.root j = P.root i
    · have he : j = i := P.root.injective h
      subst j
      simp
    · exact (abs_le.mp (hl i j h hjneg)).1
  have hkne : P.root k ≠ P.root i := by
    intro h
    have he : k = i := P.root.injective h
    subst k
    exact P.ne_zero' j (by simpa using hk.symm)
  have hkneg : P.root k ≠ -P.root i := by
    intro h
    have he : k = P.reflectionPerm i i := P.root_eq_neg_iff.mp h
    have hp : P.pairing i k = -2 := by simp [he]
    omega
  have hbound := (abs_le.mp (hl i k hkne hkneg)).2
  have hij : P.pairing i j = -1 := by omega
  have he : P.reflectionPerm i j = k := by
    apply P.coroot.injective
    rw [P.coroot_reflectionPerm, P.coreflection_apply_coroot, hij, neg_one_zsmul,
      sub_neg_eq_add, add_comm, hk]
  have h0 : g 0 = 1 := by
    have h := hg 0 (P.root i)
    simpa [hi] using h.symm
  let f : Multiplicative M →* ℂˣ :=
    { toFun := fun x => g x.toAdd
      map_one' := h0
      map_mul' := fun x y => hg x.toAdd y.toAdd }
  rw [← he, P.root_reflectionPerm, P.reflection_apply_root]
  change f (Multiplicative.ofAdd (P.root j - P.pairing j i • P.root i)) = 1
  have fi : f (Multiplicative.ofAdd (P.root i)) = 1 := hi
  have fj : f (Multiplicative.ofAdd (P.root j)) = 1 := hj
  simp [ofAdd_sub, ofAdd_zsmul, fi, fj]
