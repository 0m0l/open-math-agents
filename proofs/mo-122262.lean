import OMAStatements.S_mo_122262

open OMA.S_mo_122262
open scoped OMA.S_mo_122262 Matrix

namespace OMA.P_mo_122262

lemma centralizer_square (c : G) (hc : c ∈ Centralizer) :
    ∃ u : Adelesˣ, Matrix.GeneralLinearGroup.det c = u * u := by
  have h : c * gamma = gamma * c :=
    Subgroup.mem_centralizer_singleton_iff.mp hc
  have hmat : c.val * gamma.val = gamma.val * c.val :=
    congrArg Units.val h
  have h10 : c.val 1 0 = 0 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) Adeles => M 0 0) hmat
    simp [Matrix.mul_apply, Fin.sum_univ_two, gamma,
      Matrix.GeneralLinearGroup.upperRightHom] at hh
    first | exact hh | exact hh.symm | exact add_left_cancel (show c.val 0 0 + c.val 1 0 = c.val 0 0 + 0 by simpa using hh.symm)
  have hdiag : c.val 0 0 = c.val 1 1 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) Adeles => M 0 1) hmat
    simp [Matrix.mul_apply, Fin.sum_univ_two, gamma,
      Matrix.GeneralLinearGroup.upperRightHom] at hh
    exact add_right_cancel (hh.trans (add_comm _ _))
  have hd : c.val.det = c.val 0 0 * c.val 0 0 := by
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, ← hdiag]
  have hu2 : IsUnit c.val.det := (Matrix.GeneralLinearGroup.det c).isUnit
  rw [hd] at hu2
  have hu : IsUnit (c.val 0 0) := isUnit_of_mul_isUnit_left hu2
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, Units.ext ?_⟩
  change c.val.det = (u : Adeles) * (u : Adeles)
  rw [hu, hd]

lemma degree_even (c : G) (hc : c ∈ Centralizer) :
    ∃ n : ℤ, (degree c).toAdd = n + n := by
  obtain ⟨u, hu⟩ := centralizer_square c hc
  refine ⟨(ideleDegree u).toAdd, ?_⟩
  change (ideleDegree (Matrix.GeneralLinearGroup.det c)).toAdd = _
  rw [hu, map_mul]
  rfl

lemma odd_degree_exists : ∃ g : G, (degree g).toAdd = -1 := by
  classical
  let x : Infinity := (RatFunc.X : Global)
  have hx : Valued.v x = WithZero.exp (1 : ℤ) := by
    rw [RatFunc.valuedCompletionAtInfty.def]
    letI : Valued Global (WithZero (Multiplicative ℤ)) := RatFunc.inftyValued Constant
    change (RatFunc.inftyValued Constant).extensionValuation
      (RatFunc.X : Global) = _
    rw [Valued.extensionValuation_apply_coe]
    exact RatFunc.inftyValuation.X Constant
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  let u : Infinityˣ := Units.mk0 x hx0
  let a : Adelesˣ := (MulEquiv.prodUnits (M := FiniteAdeles) (N := Infinity)).symm (1, u)
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) a
  refine ⟨g, ?_⟩
  change (ideleDegree (Matrix.GeneralLinearGroup.det g)).toAdd = _
  rw [hg]
  have ha1 : Units.map (RingHom.fst FiniteAdeles Infinity).toMonoidHom a = 1 :=
    Units.ext rfl
  have ha2 : Units.map (RingHom.snd FiniteAdeles Infinity).toMonoidHom a = u :=
    Units.ext rfl
  change ((finiteDegree (Units.map (RingHom.fst FiniteAdeles Infinity).toMonoidHom a)) *
    (infinityDegree (Units.map (RingHom.snd FiniteAdeles Infinity).toMonoidHom a))).toAdd = _
  rw [ha1, ha2, map_one, one_mul]
  change -WithZero.log (Valued.v x) = _
  rw [hx, WithZero.log_exp]

end OMA.P_mo_122262

open OMA.P_mo_122262

theorem OMA.solution : type_of% @OMA.S_mo_122262.main := by
  intro h
  obtain ⟨g, hg⟩ := odd_degree_exists
  obtain ⟨q, hq⟩ := h (Quotient.mk _ g)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  have heq : Quotient.mk (QuotientGroup.rightRel Centralizer) (a : G) =
      Quotient.mk (QuotientGroup.rightRel Centralizer) g := hq
  have hc : g * (a : G)⁻¹ ∈ Centralizer :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
  obtain ⟨n, hn⟩ := degree_even _ hc
  have ha : degree (a : G) = 1 := a.property
  rw [map_mul, map_inv, ha, inv_one, mul_one, hg] at hn
  omega
