import OMAStatements.S_mo_177678

open OMA.S_mo_177678 FreeAbelianGroup

noncomputable instance OMA.divCx : DivisibleBy (Additive ℂˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ (by
    intro n hn x
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    all_goals
      have hm : 0 < m := by omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : ℂ) hm
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega)] at hz
        exact x.toMul.ne_zero hz.symm
    · refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
      apply Additive.toMul.injective
      ext; simp [hz]
    · refine ⟨-Additive.ofMul (Units.mk0 z hz0), ?_⟩
      apply Additive.toMul.injective
      ext; simp [hz])

theorem OMA.lift_rel_zero {G : Type} [Group G] (a : G × G → Additive ℂˣ) (ha : Cocycle a) :
    relations G ≤ (FreeAbelianGroup.lift a).ker := by
  unfold relations
  rw [AddSubgroup.closure_le]
  rintro r ⟨x, y, z, rfl⟩
  simp [AddMonoidHom.mem_ker, ha x y z]

theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  intro G _ _ K b hb j
  constructor
  · intro hker
    let g : FreeAbelianGroup (K × K) ⧸ j.ker →+ Additive ℂˣ :=
      QuotientAddGroup.lift j.ker (FreeAbelianGroup.lift b) hker
    obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (A := Additive ℂˣ)).extension_property_addMonoidHom
      (QuotientAddGroup.kerLift j) (QuotientAddGroup.kerLift_injective j) g
    refine ⟨fun p => h (QuotientAddGroup.mk' (relations G) (of p)), ?_, fun _ => 0, ?_⟩
    · intro x y z
      have hm : of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z)) ∈ relations G :=
        AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
      have hq : (QuotientAddGroup.mk' (relations G)) (of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr hm
      rw [map_sub, map_add, map_add] at hq
      have := congrArg h hq
      rw [map_sub, map_add, map_add, map_zero] at this
      exact sub_eq_zero.mp this
    · intro x y
      have := DFunLike.congr_fun hh (QuotientAddGroup.mk (of (x, y)))
      simp only [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk, g,
        QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of] at this
      simp only [add_zero, sub_zero]
      rw [sub_eq_zero]
      exact this
  · rintro ⟨a, ha, c, hc⟩
    classical
    let c' : G → Additive ℂˣ := fun g => if hg : g ∈ K then c ⟨g, hg⟩ else 0
    let a' : G × G → Additive ℂˣ := fun p => a p - (c' p.1 + c' p.2 - c' (p.1 * p.2))
    have ha' : Cocycle a' := by
      intro x y z
      have := ha x y z
      simp only [a', mul_assoc] at this ⊢
      rw [← sub_eq_zero] at this ⊢
      rw [← this]; abel
    have hres : ∀ x y : K, a' ((x : G), (y : G)) = b (x, y) := by
      intro x y
      have := hc x y
      simp only [a', c', SetLike.coe_mem, dite_true, ← Subgroup.coe_mul]
      simp only [Subtype.coe_eta]
      rw [sub_eq_iff_eq_add] at this
      rw [this]; abel
    have hcomp : FreeAbelianGroup.lift b =
        (QuotientAddGroup.lift (relations G) (FreeAbelianGroup.lift a') (OMA.lift_rel_zero a' ha')).comp j := by
      ext ⟨x, y⟩
      simp [j, hres]
    intro w hw
    rw [AddMonoidHom.mem_ker] at hw ⊢
    rw [hcomp, AddMonoidHom.comp_apply, hw, map_zero]
