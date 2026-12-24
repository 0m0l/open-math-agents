import OMAStatements.S_mo_424658
import Mathlib
-- Credit: @pankajarm

theorem OMA.x217w3_ker424658 {G : Type*} [Group G] :
    (MulAut.conj (G := G)).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have hx := congrArg (fun f : MulAut G => f x) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at hx
    rw [mul_inv_eq_iff_eq_mul] at hx
    exact hx.symm
  · intro h
    ext x
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [mul_inv_eq_iff_eq_mul]
    exact (h x).symm

theorem OMA.x217w3_all424658 {G : Type*} [Group G] :
    (MulAut.conj (G := G)).ker = Subgroup.center G ∧
      (∃ Φ : (G ⧸ Subgroup.center G) →* MulAut G,
        Function.Injective Φ ∧ Φ.range = (MulAut.conj (G := G)).range) ∧
      (MulAut.conj (G := G)).range.Normal := by
  have hk := OMA.x217w3_ker424658 (G := G)
  refine ⟨hk, ?_, ?_⟩
  · refine ⟨QuotientGroup.lift (Subgroup.center G) MulAut.conj
      (fun x hx => by rw [← hk] at hx; exact hx), ?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        intro h
        rw [QuotientGroup.lift_mk] at h
        rw [QuotientGroup.eq_one_iff, ← hk]
        exact h
    · ext φ
      constructor
      · rintro ⟨q, rfl⟩
        induction q using QuotientGroup.induction_on with
        | H g => exact ⟨g, (QuotientGroup.lift_mk _ _ _).symm⟩
      · rintro ⟨g, rfl⟩
        exact ⟨(g : G ⧸ Subgroup.center G), QuotientGroup.lift_mk _ _ _⟩
  · refine ⟨fun n hn φ => ?_⟩
    obtain ⟨g, rfl⟩ := hn
    refine ⟨φ g, ?_⟩
    ext x
    simp only [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv, MulAut.apply_inv_self]

theorem OMA.solution : type_of% @OMA.S_mo_424658.main :=
  fun {G} _ => OMA.x217w3_all424658 (G := G)
