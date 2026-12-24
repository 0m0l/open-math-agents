import OMAStatements.S_mo_414391
import Mathlib

-- Problem: mo-414391
-- Upstream: https://mathoverflow.net/questions/414391
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_414391
open OMA.S_mo_414391

instance (V : F2Vec) : Std.Associative V.add := ⟨V.add_assoc⟩
instance (V : F2Vec) : Std.Commutative V.add := ⟨V.add_comm⟩

lemma az (V : F2Vec) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

lemma solve (V : F2Vec) {x y z : V.Carrier} (e : V.add x y = z) :
    x = V.add z y := by
  rw [← e, V.add_assoc, V.add_self, az]

lemma dh {H M : DGMod} (S : SDR H M) (a : M.V.Carrier) :
    M.d.toFun (S.h.toFun a) = M.V.add (M.V.add a (S.i.f.toFun (S.p.f.toFun a)))
      (S.h.toFun (M.d.toFun a)) :=
  solve M.V (S.homotopy a).symm

lemma pairs (V : F2Vec) (u v w t : V.Carrier) {x y : V.Carrier}
    (e : x = V.add (V.add u u) (V.add (V.add v v)
      (V.add (V.add w w) (V.add (V.add t t) y)))) : x = y := by
  simpa only [V.add_self, V.zero_add] using e

lemma st (A : DGAlg) (H : DGMod) (S : SDR H A.M) (x y z : H.V.Carrier) :
    H.V.add (H.d.toFun (transM3 S x y z))
      (H.V.add (transM3 S (H.d.toFun x) y z)
        (H.V.add (transM3 S x (H.d.toFun y) z) (transM3 S x y (H.d.toFun z)))) =
    H.V.add (transM2 S (transM2 S x y) z) (transM2 S x (transM2 S y z)) := by
  unfold transM3 transM2
  rw [S.p.comm]
  simp only [← S.p.f.map_add]
  apply congrArg S.p.f.toFun
  simp only [A.M.d.map_add, A.leibniz, dh, S.i.comm, S.h.map_add,
    A.mul_add_left, A.mul_add_right, A.mul_assoc]
  let a := S.i.f.toFun x
  let b := S.i.f.toFun y
  let c := S.i.f.toFun z
  let h := S.h.toFun
  let j := fun r => S.i.f.toFun (H.d.toFun r)
  apply pairs A.M.V (A.mul a (A.mul b c))
    (A.mul (h (A.mul a b)) (j z)) (A.mul (j x) (h (A.mul b c)))
    (A.M.V.add (A.M.V.add (A.mul (h (A.mul (j x) b)) c) (A.mul (h (A.mul a (j y))) c))
      (A.M.V.add (A.mul a (h (A.mul (j y) c))) (A.mul a (h (A.mul b (j z))))))
  dsimp only [a, b, c, h, j]
  ac_rfl

lemma cup (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M) (x y : H.V.Carrier) :
    H.V.add (H.d.toFun (transCup1 S x y))
      (H.V.add (transCup1 S (H.d.toFun x) y) (transCup1 S x (H.d.toFun y))) =
    H.V.add (transM2 S x y) (transM2 S y x) := by
  unfold transCup1 transM2
  rw [S.p.comm]
  have bd := solve _ (C.cup1_boundary (S.i.f.toFun x) (S.i.f.toFun y))
  simp only [C.A.M.d.map_add, bd, dh, C.A.leibniz, S.i.comm, S.h.map_add,
    S.p.f.map_add, S.pi_id, H.V.add_self, H.V.zero_add]
  let a := S.i.f.toFun x
  let b := S.i.f.toFun y
  let u := S.i.f.toFun (H.d.toFun x)
  let v := S.i.f.toFun (H.d.toFun y)
  let f := fun r s => S.p.f.toFun (S.h.toFun (C.A.mul r s))
  apply pairs H.V (S.p.f.toFun (C.cup1 u b)) (S.p.f.toFun (C.cup1 a v))
    (H.V.add (f u b) (f b u)) (H.V.add (f a v) (f v a))
  dsimp only [a, b, u, v, f]
  ac_rfl

lemma sq (C : Cup1Alg) (x : C.A.M.V.Carrier) (hx : IsCocycle C.A.M x) :
    IsCocycle C.A.M (C.cup1 x x) := by
  unfold IsCocycle at *
  simpa only [hx, C.cup1_zero_left, C.cup1_zero_right, az, F2Vec.add_self] using
    C.cup1_boundary x x

lemma obs (C D : Cup1Alg) (hd : IsStrictComm D) (q : Nonempty (Cup1QuasiIso C D))
    (x : C.A.M.V.Carrier) (hx : IsCocycle C.A.M x) : IsCoboundary C.A.M (C.cup1 x x) := by
  obtain ⟨f⟩ := q
  apply f.qiso.1 _ (sq C x hx)
  unfold IsStrictComm at hd
  simpa only [Cohomologous, hd, az] using f.preserves_sq1 x hx

def bits : F2Vec where
  Carrier := Bool
  zero := false
  add := Bool.xor
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide

def space : DGMod where
  V := bits
  d := ⟨fun _ => false, rfl, fun _ _ => rfl⟩
  d_sq := fun _ => rfl

def alg : DGAlg where
  M := space
  mul := fun _ _ => false
  mul_zero_left := fun _ => rfl
  mul_zero_right := fun _ => rfl
  mul_add_left := fun _ _ _ => rfl
  mul_add_right := fun _ _ _ => rfl
  mul_assoc := fun _ _ _ => rfl
  leibniz := fun _ _ => rfl

def exampleC : Cup1Alg where
  A := alg
  cup1 := Bool.and
  cup1_zero_left := by intro b; cases b <;> rfl
  cup1_zero_right := by intro a; cases a <;> rfl
  cup1_add_left := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  cup1_add_right := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  cup1_boundary := by intro a b; cases a <;> cases b <;> rfl

def ident : DGMap space space := ⟨⟨id, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

def retract : SDR space exampleC.A.M where
  i := ident
  p := ident
  h := space.d
  pi_id := fun _ => rfl
  homotopy := bits.add_self

end OMA.Aux_mo_414391

open OMA.S_mo_414391 OMA.Aux_mo_414391

theorem OMA.solution : type_of% @OMA.S_mo_414391.main := by
  refine ⟨?_, ?_, obs, ?_⟩
  · intro A H S
    refine ⟨?_, st A H S, ?_⟩
    · intro x y
      unfold transM2
      rw [S.p.comm, A.leibniz, S.i.comm, S.i.comm, S.p.f.map_add]
    · intro hd x y z
      have e := st A H S x y z
      simp only [hd, transM3, S.i.f.map_zero, A.mul_zero_left, A.mul_zero_right,
        S.h.map_zero, A.M.V.zero_add, S.p.f.map_zero, H.V.zero_add] at e
      exact (solve _ e.symm).trans (H.V.zero_add _)
  · intro C H S
    refine ⟨cup C H S, ?_⟩
    intro x hx
    have hi : IsCocycle C.A.M (S.i.f.toFun x) := by
      unfold IsCocycle at *
      rw [S.i.comm, hx, S.i.f.map_zero]
    have hc := sq C _ hi
    unfold IsCocycle at hc
    simp only [transCup1, C.A.M.V.add_self, S.h.map_zero, az]
    constructor
    · unfold IsCocycle
      rw [S.p.comm, hc, S.p.f.map_zero]
    · refine ⟨S.h.toFun (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)), ?_⟩
      rw [dh, hc, S.h.map_zero, az, C.A.M.V.add_comm]
  · refine ⟨exampleC, space, retract, true, fun _ => rfl, rfl, ?_, ?_⟩
    · exact Ne.symm Bool.false_ne_true
    · intro D hd q
      obtain ⟨y, hy⟩ := obs exampleC D hd q true rfl
      exact Bool.false_ne_true hy
