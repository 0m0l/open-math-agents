import OMAStatements.S_mo_267277

namespace OMA_Helpers

open OMA.S_mo_267277

variable {G : Type} [Group G] (H : Subgroup G)

abbrev normalizer := Subgroup.normalizer (H : Set G)

def rightMul (n : normalizer H) : G ⧸ H → G ⧸ H :=
  Quotient.map' (fun a : G => a * (n : G)⁻¹) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp n.2 (a⁻¹ * b)).mp hab)

theorem rightMul_mk (n : normalizer H) (a : G) :
    rightMul H n (QuotientGroup.mk a) = QuotientGroup.mk (a * (n : G)⁻¹) := rfl

def perm (n : normalizer H) : autG G H :=
  ⟨{
    toFun := rightMul H n
    invFun := rightMul H n⁻¹
    left_inv := by
      intro q
      refine QuotientGroup.induction_on q fun a => ?_
      rw [rightMul_mk, rightMul_mk]
      simp [mul_assoc]
    right_inv := by
      intro q
      refine QuotientGroup.induction_on q fun a => ?_
      rw [rightMul_mk, rightMul_mk]
      simp [mul_assoc]
  }, by
    intro g q
    refine QuotientGroup.induction_on q fun a => ?_
    change rightMul H n (g • QuotientGroup.mk a) = g • rightMul H n (QuotientGroup.mk a)
    simp only [MulAction.Quotient.smul_mk, rightMul_mk, smul_eq_mul, mul_assoc]⟩

def action : normalizer H →* autG G H where
  toFun := perm H
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro q
    refine QuotientGroup.induction_on q fun a => ?_
    change rightMul H 1 (QuotientGroup.mk a) = QuotientGroup.mk a
    simp [rightMul_mk]
  map_mul' n m := by
    apply Subtype.ext
    apply Equiv.ext
    intro q
    refine QuotientGroup.induction_on q fun a => ?_
    change rightMul H (n * m) (QuotientGroup.mk a) =
      rightMul H n (rightMul H m (QuotientGroup.mk a))
    simp [rightMul_mk, mul_assoc]

theorem fixed_iff (g x : G) :
    g • (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk x ↔ x⁻¹ * g * x ∈ H := by
  rw [eq_comm, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, mul_assoc]

theorem perm_ext {u v : autG G H}
    (h : u.1 (QuotientGroup.mk 1) = v.1 (QuotientGroup.mk 1)) : u = v := by
  apply Subtype.ext
  apply Equiv.ext
  intro q
  refine QuotientGroup.induction_on q fun a => ?_
  have ha : a • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk a := by
    simp [MulAction.Quotient.smul_mk, smul_eq_mul]
  change u.1 (QuotientGroup.mk a) = v.1 (QuotientGroup.mk a)
  rw [← ha, u.2 a _, v.2 a _, h]

theorem action_surjective : Function.Surjective (action H) := by
  intro u
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (u.1 (QuotientGroup.mk 1))
  have nx : x ∈ normalizer H := by
    apply Subgroup.mem_normalizer_iff''.mpr
    intro g
    have hg : (g • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1) ↔
        g • (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk x := by
      rw [hx, ← u.2 g _]
      exact u.1.injective.eq_iff.symm
    rw [fixed_iff, fixed_iff] at hg
    simpa using hg
  refine ⟨(⟨x, nx⟩ : normalizer H)⁻¹, perm_ext H ?_⟩
  change rightMul H (⟨x, nx⟩ : normalizer H)⁻¹ (QuotientGroup.mk 1) = _
  simpa [rightMul_mk] using hx

theorem action_ker : (action H).ker = H.subgroupOf (normalizer H) := by
  ext n
  have hn : (action H n).1 (QuotientGroup.mk 1) =
      (1 : autG G H).1 (QuotientGroup.mk 1) ↔ (n : G) ∈ H := by
    change rightMul H n (QuotientGroup.mk 1) = QuotientGroup.mk 1 ↔ _
    rw [rightMul_mk, one_mul, QuotientGroup.eq]
    simp
  change action H n = 1 ↔ (n : G) ∈ H
  exact ⟨fun h => hn.mp (by rw [h]), fun h => perm_ext H (hn.mpr h)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_267277.main := by
  intro G _ H
  dsimp only
  exact ⟨QuotientGroup.liftEquiv _ (OMA_Helpers.action_surjective H)
    (OMA_Helpers.action_ker H).symm⟩
