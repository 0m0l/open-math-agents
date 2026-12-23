import OMAStatements.S_mo_50940

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_50940 WeierstrassCurve

private abbrev Pr := {p : ℕ // p.Prime}
private def pu (p : Pr) : ℚˣ :=
  Units.mk0 (p.val : ℚ) (by exact_mod_cast p.property.ne_zero)
private def twist (p : Pr) := branchModel (-1) 0 1 (pu p)

private lemma c4_twist (p : Pr) : (twist p).c₄ = 48*(p.val : ℚ)^2 := by
  simp [twist, branchModel, c₄, b₂, b₄, pu]
  <;> ring

private lemma elliptic_twist (p : Pr) : (twist p).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have h : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  simp [twist, branchModel, Δ, b₂, b₄, b₆, b₈, pu, h]

private lemma twist_injective : Function.Injective (fun p : Pr => curveClass (twist p)) := by
  intro p q he
  by_contra hne
  have hn : p.val ≠ q.val := fun h => hne (Subtype.ext h)
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨C,hC⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact he)
  have eqc := congrArg WeierstrassCurve.c₄ hC
  rw [variableChange_c₄, c4_twist, c4_twist] at eqc
  let u : ℚ := (C.u⁻¹ : ℚˣ)
  have h : u^4*(q.val : ℚ)^2 = (p.val : ℚ)^2 := by
    change (↑(C.u⁻¹) : ℚ)^4 * _ = _ at eqc
    dsimp [u]
    linarith only [eqc]
  have hu : u ≠ 0 := Units.ne_zero _
  have hq : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.property.ne_zero
  have hval := congrArg (padicValRat p.val) h
  rw [padicValRat.mul (pow_ne_zero _ hu) (pow_ne_zero _ hq),
    padicValRat.pow, padicValRat.pow, padicValRat.pow,
    padicValRat.self p.property.one_lt, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (fun hd => hn ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd))] at hval
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro h
  have hf := h (-1) 0 1 (by norm_num) (by norm_num) (by norm_num)
  letI : Infinite Pr := Nat.infinite_setOfPred_prime.to_subtype
  apply (Set.infinite_range_of_injective twist_injective)
  apply hf.subset
  rintro _ ⟨p,rfl⟩
  exact ⟨pu p, elliptic_twist p, rfl⟩
