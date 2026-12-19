import OMAStatements.S_mo_368909
import Mathlib

-- Problem: mo-368909
-- Upstream: https://mathoverflow.net/questions/368909
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_368909
open OMA.S_mo_368909

abbrev groupOf {A : Type} (g : AddAbGrp A) : AddCommGroup A :=
  let _ : Zero A := ⟨g.zero⟩
  let _ : Add A := ⟨g.add⟩
  let _ : Neg A := ⟨g.neg⟩
  { nsmul := nsmulRec
    zsmul := zsmulRec
    add := g.add
    zero := g.zero
    neg := g.neg
    add_assoc := g.add_assoc
    zero_add := g.zero_add
    add_zero a := (g.add_comm _ _).trans (g.zero_add a)
    add_comm := g.add_comm
    neg_add_cancel := g.neg_add_cancel }

variable {S : RelHomSeq}

lemma scale {A : Type} (g : AddAbGrp A) (n : ℕ) (x : A) :
    let _ := groupOf g
    nsmul g n x = n • x := by
  let _ := groupOf g
  induction n with
  | zero => exact (zero_smul ℕ x).symm
  | succ n ih =>
    change x + nsmul g n x = _
    rw [ih, succ_nsmul, add_comm]

lemma kills (D : FactorHom S) (y : S.Hrel) (h : S.d.toFun y = S.gHA1.zero) :
    D.hom.toFun y = S.gHrel.zero := by
  obtain ⟨x, rfl⟩ := (S.exact_Hrel y).mp h
  exact D.vanish_j x

def variation (P : UnipotentMonodromy S) : FactorHom S := by
  let _ := groupOf S.gHrel
  let _ := groupOf S.gHA1
  let f : S.Hrel →+ S.Hrel := AddMonoidHom.mk' P.aut.toFun P.aut.map_add
  let d : S.Hrel →+ S.HA1 := AddMonoidHom.mk' S.d.toFun S.d.map_add
  refine ⟨⟨fun z => f z - z, ?_⟩, ?_, ?_⟩
  · intro a b
    change f (a + b) - (a + b) = (f a - a) + (f b - b)
    rw [map_add]
    abel
  · intro x
    exact sub_eq_zero.mpr (P.fix_j x)
  · intro z
    change d (f z - z) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (P.fix_d z)

def liftVar (D : FactorHom S) : UnipotentMonodromy S := by
  let _ := groupOf S.gHrel
  let _ := groupOf S.gHA1
  let f : S.Hrel →+ S.Hrel := AddMonoidHom.mk' D.hom.toFun D.hom.map_add
  let d : S.Hrel →+ S.HA1 := AddMonoidHom.mk' S.d.toFun S.d.map_add
  have sq (z) : f (f z) = 0 := kills D _ (D.land_ker_d z)
  refine ⟨⟨fun z => z + f z, fun z => z - f z, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    simp [map_add, sq]
  · intro z
    simp [map_sub, sq]
  · intro a b
    change a + b + f (a + b) = (a + f a) + (b + f b)
    rw [map_add]
    abel
  · intro x
    exact (congrArg (S.j.toFun x + ·) (D.vanish_j x)).trans (add_zero _)
  · intro z
    change d (z + f z) = d z
    rw [map_add, show d (f z) = 0 from D.land_ker_d z, add_zero]

def pack (A : Type) [AddCommGroup A] : AddAbGrp A :=
  ⟨(· + ·), 0, Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩

def toy : RelHomSeq where
  HA := ℤ
  HX := ℤ
  Hrel := ℤ × ℤ
  HA1 := ℤ
  HX1 := ℤ
  gHA := pack ℤ
  gHX := pack ℤ
  gHrel := pack (ℤ × ℤ)
  gHA1 := pack ℤ
  gHX1 := pack ℤ
  i := ⟨fun _ => 0, by intros; exact (zero_add (0 : ℤ)).symm⟩
  j := ⟨fun x => (x, 0), by intros; exact Prod.ext rfl (zero_add (0 : ℤ)).symm⟩
  d := ⟨Prod.snd, by intros; rfl⟩
  i' := ⟨fun _ => 0, by intros; exact (zero_add (0 : ℤ)).symm⟩
  exact_HX x := by
    constructor
    · exact fun h => ⟨0, (congrArg Prod.fst h).symm⟩
    · rintro ⟨_, h⟩
      exact Prod.ext h.symm rfl
  exact_Hrel z := by
    constructor
    · exact fun h => ⟨z.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  exact_HA1 w := ⟨fun _ => ⟨(0, w), rfl⟩, fun _ => rfl⟩

def shear : FactorHom toy :=
  ⟨⟨fun z => (z.2, 0), by intros; exact Prod.ext rfl (zero_add (0 : ℤ)).symm⟩,
    fun _ => rfl, fun _ => rfl⟩

lemma power (P : UnipotentMonodromy S) (n : ℕ) (z : S.Hrel) :
    iter P.aut.toFun n z = S.gHrel.add z (nsmul S.gHrel n ((variation P).hom.toFun z)) := by
  let _ := groupOf S.gHrel
  let f : S.Hrel →+ S.Hrel := AddMonoidHom.mk' P.aut.toFun P.aut.map_add
  let y := (variation P).hom.toFun z
  have fixed : f y = y := by
    obtain ⟨x, hx⟩ := (S.exact_Hrel y).mp ((variation P).land_ker_d z)
    rw [← hx]
    exact P.fix_j x
  rw [scale]
  change iter P.aut.toFun n z = z + n • y
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    change f (iter P.aut.toFun n z) = _
    rw [ih, map_add, map_nsmul, fixed, succ_nsmul]
    change f z + n • y = z + (n • y + (f z - z))
    abel

end OMA.Aux_mo_368909

open OMA.S_mo_368909 OMA.Aux_mo_368909

theorem OMA.solution : type_of% @OMA.S_mo_368909.main := by
  constructor
  · intro S
    let _ := groupOf S.gHrel
    let _ := groupOf S.gHA1
    let d : S.Hrel →+ S.HA1 := AddMonoidHom.mk' S.d.toFun S.d.map_add
    have mem (P : UnipotentMonodromy S) (z) :=
      (S.exact_Hrel _).mp ((variation P).land_ker_d z)
    refine ⟨⟨variation, liftVar, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_,
      fun P z => kills _ _ ((variation P).land_ker_d z), power⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro P z
      change z + (P.aut.toFun z - z) = P.aut.toFun z
      abel
    · intro D z
      change z + D.hom.toFun z - z = D.hom.toFun z
      abel
    · intro P Q z
      let f : S.Hrel →+ S.Hrel := AddMonoidHom.mk' P.aut.toFun P.aut.map_add
      have h : f (Q.aut.toFun z - z) = Q.aut.toFun z - z := by
        obtain ⟨x, hx⟩ := mem Q z
        change S.j.toFun x = Q.aut.toFun z - z at hx
        rw [← hx]
        exact P.fix_j x
      rw [map_sub] at h
      change f (Q.aut.toFun z) - z = (f z - z) + (Q.aut.toFun z - z)
      rw [← h]
      abel
    · rintro P R hc hi _ ⟨z, rfl⟩
      rw [← hc, hi]
    · intro P hi hj z
      obtain ⟨x, hx⟩ := (S.exact_Hrel z).mp (hi _ ((S.exact_HA1 _).mpr ⟨z, rfl⟩))
      rw [← hx, hj]
    · intro P hs hd z
      apply sub_eq_zero.mp
      have h : d (P.toFun z - z) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (hd z)
      obtain ⟨x, hx⟩ := (S.exact_Hrel _).mp h
      exact hx.symm.trans ((S.exact_HX x).mpr (hs x))
    · intro P m ho ht z
      apply sub_eq_zero.mp
      apply ht _ (mem P z)
      have h := ho z
      rw [power] at h
      exact add_left_cancel (h.trans (add_zero z).symm)
    · intro P ht hf z
      obtain ⟨m, hm, hz⟩ := ht _ ⟨z, rfl⟩
      apply sub_eq_zero.mp
      apply hf _ m hm (mem P z)
      let D := variation P
      let g : S.Hrel →+ S.Hrel := AddMonoidHom.mk' D.hom.toFun D.hom.map_add
      rw [scale] at hz ⊢
      change m • g z = 0
      rw [← map_nsmul]
      apply kills D
      change d (m • z) = 0
      rw [map_nsmul]
      exact hz
  · refine ⟨toy, liftVar shear, fun h => ?_⟩
    have e : (0 : ℤ) + 1 = 0 := congrArg Prod.fst (h (0, 1))
    omega
