import OMAStatements.S_mo_309398
import Mathlib

-- Problem: mo-309398
-- Upstream: https://mathoverflow.net/questions/309398
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_309398
open OMA.S_mo_309398

instance (G : Grp) : Group G.carrier :=
  letI : Mul G.carrier := ⟨G.mul⟩
  letI : One G.carrier := ⟨G.one⟩
  letI : Inv G.carrier := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.inv_mul

def pack (A : Type) [Group A] : Grp :=
  ⟨A, 1, (· * ·), Inv.inv, mul_assoc, one_mul, inv_mul_cancel⟩

lemma cancelZero (A : AbGrp) (x y : A.carrier)
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have e := congrArg (fun z => A.add z y) h
  change A.add (A.add x (A.neg y)) y = A.add A.zero y at e
  rwa [A.add_assoc, A.add_comm (A.neg y), A.add_neg, A.add_comm x,
    A.zero_add, A.zero_add] at e

lemma sendsZero {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h := hf A.zero A.zero
  rw [A.zero_add] at h
  have e := congrArg (fun z => B.add z (B.neg (f A.zero))) h
  change B.add (f A.zero) _ = B.add (B.add _ _) _ at e
  rw [B.add_assoc, B.add_neg, B.add_comm (f A.zero) B.zero, B.zero_add] at e
  exact e.symm

def unitAb : AbGrp :=
  ⟨Unit, (), fun _ _ => (), id, by intros; rfl, by intros; rfl,
    by intros; rfl, by intros; rfl⟩

def embed {X : CrossedMod} {V : AbGrp} (R : HeartRep X V) : TwoRep X where
  V0 := V
  V1 := unitAb
  R0 := R.rep
  R1 := ⟨fun _ _ => (), by intros; rfl, by intros; rfl, by intros; rfl⟩
  d := ⟨⟨fun _ => V.zero, fun _ _ => (V.zero_add _).symm⟩,
    fun g _ => (sendsZero (A := V) (B := V) _ (R.rep.rho_add g)).symm⟩
  s := fun _ _ => ()
  s_add := by intros; rfl
  d_s := by
    intro h v
    change V.zero = V.add (R.rep.rho (X.bd h) v) (V.neg v)
    rw [R.triv_bd, V.add_neg]
  s_d := by intros; rfl
  s_mul := by intros; rfl
  s_equiv := by intros; rfl

def plusPair (x y : Bool × Bool) := (xor x.1 y.1, xor x.2 y.2)
def flipPair (g : Bool) (x : Bool × Bool) := if g then x.swap else x

def bitG : Grp := ⟨Bool, false, xor, id, by decide, by decide, by decide⟩
def pairG : Grp := ⟨Bool × Bool, (false,false), plusPair, id,
  by decide, by decide, by decide⟩
def bitA : AbGrp := ⟨Bool, false, xor, id, by decide, by decide, by decide, by decide⟩
def pairA : AbGrp := ⟨Bool × Bool, (false,false), plusPair, id,
  by decide, by decide, by decide, by decide⟩

def twisted : CrossedMod where
  G := bitG
  H := pairG
  bd := fun _ => false
  bd_mul := by intros; rfl
  act := flipPair
  act_one := by intros; rfl
  act_mul_g := by unfold bitG pairG; dsimp; decide
  act_mul_h := by unfold bitG pairG; dsimp; decide
  equivar := by unfold bitG pairG; dsimp; decide
  peiffer := by unfold pairG; dsimp; decide

def exampleRep : TwoRep twisted where
  V0 := bitA
  V1 := pairA
  R0 := ⟨fun _ v => v, by intros; rfl, by intros; rfl, by intros; rfl⟩
  R1 := ⟨flipPair, twisted.act_mul_h, twisted.act_one, twisted.act_mul_g⟩
  d := ⟨⟨fun _ => false, by intros; rfl⟩, by intros; rfl⟩
  s := fun h v => Bool.rec (motive := fun _ => Bool × Bool) (false,false) h v
  s_add := by simp only [twisted, pairG, bitA, pairA]; decide
  d_s := fun _ v => (bitA.add_neg v).symm
  s_d := fun _ v => (pairA.add_neg v).symm
  s_mul := by simp only [twisted, pairG, bitA, pairA]; decide
  s_equiv := by simp only [twisted, bitG, pairG, bitA, pairA]; decide

end OMA.Aux_mo_309398

open OMA.S_mo_309398 OMA.Aux_mo_309398

theorem OMA.solution : type_of% @OMA.S_mo_309398.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨?_, fun g h => ⟨_, X.equivar g h⟩, ?_⟩
    · intro a b ha
      have e := X.peiffer a b
      rw [ha, X.act_one] at e
      change b = a * b * a⁻¹ at e
      change a * b = b * a
      exact (mul_inv_eq_iff_eq_mul.mp e.symm)
    · intro g h hh
      rw [X.equivar, hh]
      change g * 1 * g⁻¹ = 1
      simp
  · intro X
    let b : X.H.carrier →* X.G.carrier :=
      MonoidHom.mk' X.bd X.bd_mul
    let N := b.range
    have : N.Normal := by
      constructor
      rintro _ ⟨h, rfl⟩ g
      exact ⟨X.act g h, X.equivar g h⟩
    let q := QuotientGroup.mk' N
    have surj := QuotientGroup.mk'_surjective N
    refine ⟨pack (X.G.carrier ⧸ N), q, map_mul q, surj,
      fun g => QuotientGroup.eq_one_iff (N := N) g, ?_, ?_, ?_⟩
    · intro V R
      let f : X.G.carrier →* Function.End V.carrier :=
        ⟨⟨R.rep.rho, funext R.rep.rho_one⟩, fun g h => funext (R.rep.rho_mul g h)⟩
      have hf : N ≤ f.ker := by
        rintro _ ⟨h, rfl⟩
        exact funext (R.triv_bd h)
      let F := QuotientGroup.lift N f hf
      refine ⟨⟨fun y => F y, ?_, R.rep.rho_one, ?_⟩, fun _ _ => rfl, ?_⟩
      · intro y
        obtain ⟨g, rfl⟩ := surj y
        exact R.rep.rho_add g
      · intro y z v
        exact congrFun (map_mul F y z) v
      · intro S hs y v
        obtain ⟨g, rfl⟩ := surj y
        exact hs g v
    · intro V S
      have ho : q 1 = 1 := map_one q
      refine ⟨⟨⟨fun g => S.rho (q g), fun g => S.rho_add (q g), ?_, ?_⟩, ?_⟩,
        fun _ _ => rfl⟩
      · change ∀ v, S.rho (q 1) v = v
        rw [ho]
        exact S.rho_one
      · intro g h v
        change S.rho (q (g * h)) v = _
        rw [map_mul]
        exact S.rho_mul _ _ _
      · intro h v
        have he : q (X.bd h) = 1 :=
          (QuotientGroup.eq_one_iff (N := N) _).mpr ⟨h, rfl⟩
        change S.rho (q (X.bd h)) v = v
        rw [he]
        exact S.rho_one v
    · intro V W R S U D hu hd f
      constructor
      · intro hf y v
        obtain ⟨g, rfl⟩ := surj y
        rw [hu, hd]
        exact hf g v
      · intro hf g v
        rw [← hu, ← hd]
        exact hf _ _
  · intro X T
    refine ⟨fun h v => ⟨_, T.d_s h v⟩, ?_, ?_, ?_, ?_, fun g a v _ => T.s_equiv g a v⟩
    · intro h v hv
      apply cancelZero T.V1
      rw [← T.s_d, hv]
      exact sendsZero (A := T.V0) (B := T.V1) _ (T.s_add h)
    · intro a v ha
      rw [T.d_s, ha, T.R0.rho_one, T.V0.add_neg]
    · intro a v ha
      rw [T.s_d, ha, T.R1.rho_one, T.V1.add_neg]
    · intro a b v _ hb
      rw [T.s_mul, hb, T.R0.rho_one]
  · intro X V R
    exact ⟨embed R, id, fun _ _ h => h, fun y => ⟨y, rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · exact ⟨twisted, exampleRep, ⟨true, (by intro h; cases h), fun _ => (by intro h; cases h)⟩,
      ⟨(true,false), (by intro h; cases h), rfl⟩, ⟨true, (true,false), rfl, (by intro h; cases h)⟩,
      ⟨(true,false), true, rfl, (by intro h; cases h)⟩, ⟨true, (true,false), rfl, (by intro h; cases h)⟩⟩
