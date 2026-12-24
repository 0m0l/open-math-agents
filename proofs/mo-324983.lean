import OMAStatements.S_mo_324983
import Mathlib

-- Problem: mo-324983
-- Upstream: https://mathoverflow.net/questions/324983
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_324983

namespace OMA.Aux_mo_324983

abbrev groupOf (A : AbGrp) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with
    add_comm := A.add_comm }

theorem classify (H : Grp) (A : AbGrp) (c d : NormCocycle2 H A) :
    ExtIso H A c d ↔ Cohomologous H A c d := by
  let inst := groupOf A
  have az (a : A.Carrier) : A.add a A.zero = a := add_zero a
  constructor
  · rintro ⟨F, _, _, _, hm, hk, hp⟩
    let f := fun x => (F (A.zero, x)).1
    have form (a : A.Carrier) (x : H.Carrier) : F (a, x) = (A.add a (f x), x) := by
      have e := hm (a, H.one) (A.zero, x)
      rw [hk] at e
      simpa only [extMul, az, c.one_left, H.one_mul, hp, d.one_left] using e
    refine ⟨f, congrArg Prod.fst (hk A.zero), ?_⟩
    intro x y
    have e := hm (A.zero, x) (A.zero, y)
    simp only [extMul, form, A.zero_add, Prod.mk.injEq, and_true] at e
    exact e.trans (A.add_comm _ _)
  · rintro ⟨f, hf, he⟩
    refine ⟨fun p => (p.1 + f p.2, p.2), fun p => (p.1 - f p.2, p.2),
      fun p => Prod.ext (add_sub_cancel_right _ _) rfl,
      fun p => Prod.ext (sub_add_cancel _ _) rfl, ?_, ?_, fun _ => rfl⟩
    · rintro ⟨a,x⟩ ⟨b,y⟩
      refine Prod.ext ?_ rfl
      change a + b + c.val x y + f (H.mul x y) = a + f x + (b + f y) + d.val x y
      have h : c.val x y + f (H.mul x y) = d.val x y + (f x + f y) := he x y
      rw [add_assoc, h]
      abel
    · intro a
      change (a + f H.one, H.one) = _
      rw [hf]
      exact Prod.ext (add_zero _) rfl

theorem trivialClass (H : Grp) (A : AbGrp) (c : NormCocycle2 H A) :
    Cohomologous H A c (zeroCocycle H A) ↔ IsCoboundary2 H A c := by
  simp only [Cohomologous, zeroCocycle, A.zero_add, IsCoboundary2]

theorem criterion (H : Grp) (A : AbGrp) (T : AdmissibleClass H A) :
    ForgetfulInjective T ↔ ∀ c, T.adm2 c → IsCoboundary2 H A c →
      AdmCohomologous T c (zeroCocycle H A) := by
  constructor
  · exact fun h c hc e => h c _ hc T.adm2_zero ((trivialClass H A c).mpr e)
  intro h c d hc hd e
  let inst := groupOf A
  have diff (a b u v : A.Carrier) :
      A.add (A.add a (A.neg b)) u = v ↔ A.add a u = A.add b v := by
    change a + -b + u = v ↔ a + u = b + v
    rw [add_right_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm v]
  have cob : IsCoboundary2 H A (subCocycle H A c d) := by
    simpa only [IsCoboundary2, subCocycle, diff, Cohomologous] using e
  simpa only [AdmCohomologous, subCocycle, zeroCocycle, A.zero_add, diff] using
    h _ (T.adm2_sub c d hc hd) cob

theorem rigid (H : Grp) (A : AbGrp) (n : Nat) (hd : IsDivisible H n)
    (ht : IsTorsion A n) (p : GrpHom H A) (h : H.Carrier) : p.map h = A.zero := by
  obtain ⟨x, rfl⟩ := hd h
  have pow (k : Nat) : p.map (grpPow H x k) = abNsmul A k (p.map x) := by
    induction k with
    | zero =>
      have e := p.map_mul H.one H.one
      rw [H.one_mul] at e
      let inst := groupOf A
      exact add_left_cancel (e.symm.trans (add_zero (p.map H.one)).symm)
    | succ k ih => rw [grpPow, p.map_mul, ih, abNsmul]
  exact (pow n).trans (ht _)

end OMA.Aux_mo_324983

open OMA.Aux_mo_324983

theorem OMA.solution : type_of% @OMA.S_mo_324983.main := by
  refine ⟨classify, criterion, ⟨rigid, ?_, ?_⟩, ?_, ?_⟩
  · intro H A n hd ht f g _ _ he x
    let inst := groupOf A
    have hm (a b : H.Carrier) :
        f (H.mul a b) - g (H.mul a b) = f a - g a + (f b - g b) := by
      have e : f a + (f b + -f (H.mul a b)) = g a + (g b + -g (H.mul a b)) := he a b
      calc
        _ = f a - g a + (f b - g b) - (f a + (f b + -f (H.mul a b))) +
            (g a + (g b + -g (H.mul a b))) := by abel
        _ = _ := by rw [e, sub_add_cancel]
    exact sub_eq_zero.mp (rigid H A n hd ht ⟨fun a => f a - g a, hm⟩ x)
  · refine ⟨?_, ?_, by change (1 : Fin 3) ≠ 0; decide, by change true ≠ false; decide⟩
    · have h : ∀ y : Fin 3, grpPow z3Grp (z3Grp.inv y) 2 = y := by
        intro y
        fin_cases y <;> rfl
      exact fun x => ⟨z3Grp.inv x, h x⟩
    · intro a
      cases a <;> rfl
  · have ns : ¬ IsCoboundary2 z2Grp z2AbGrp carryCocycle := by
      rintro ⟨f, hf, he⟩
      have e := he true true
      change xor true (f z2Grp.one) = xor (f true) (f true) at e
      rw [hf] at e
      cases h : f true <;> rw [h] at e <;> contradiction
    exact ⟨ns, fun e => ns ((trivialClass _ _ _).mp ((classify _ _ _ _).mp e))⟩
  · have ha : evenClass.adm2 doubleCarryCocycle := by
      intro x y
      exact ⟨if x && y then 1 else 0, by cases x <;> cases y <;> rfl⟩
    have hc : IsCoboundary2 z2Grp intAbGrp doubleCarryCocycle := by
      refine ⟨fun (x : Bool) => (if x then 1 else 0 : Int), rfl, ?_⟩
      intro x y
      cases x <;> cases y <;> rfl
    have hn : ¬ AdmCohomologous evenClass doubleCarryCocycle (zeroCocycle _ _) := by
      rintro ⟨f, had, hf, he⟩
      obtain ⟨k, hk⟩ := had true
      have e := he true true
      change Bool → Int at f
      change (2 : Int) + f z2Grp.one = 0 + (f true + f true) at e
      rw [hf, hk] at e
      change (2 : Int) + 0 = 0 + (2 * k + 2 * k) at e
      omega
    exact ⟨ha, hc, hn, fun h => hn ((criterion _ _ _).mp h _ ha hc)⟩
