import OMAStatements.S_mo_414391

open OMA.S_mo_414391

namespace OMA.P_mo_414391

theorem vadd_comm' (V : F2Vec) (a b : V.Carrier) : V.add a b = V.add b a := V.add_comm a b

theorem vadd_assoc' (V : F2Vec) (a b c : V.Carrier) :
    V.add (V.add a b) c = V.add a (V.add b c) := V.add_assoc a b c

theorem vadd_left_comm' (V : F2Vec) (a b c : V.Carrier) :
    V.add a (V.add b c) = V.add b (V.add a c) := by
  rw [← V.add_assoc, V.add_comm a b, V.add_assoc]

theorem vzero_add' (V : F2Vec) (a : V.Carrier) : V.add V.zero a = a := V.zero_add a

theorem vadd_zero' (V : F2Vec) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm]; exact V.zero_add a

theorem vadd_self' (V : F2Vec) (a : V.Carrier) : V.add a a = V.zero := V.add_self a

theorem vadd_self_left' (V : F2Vec) (a b : V.Carrier) : V.add a (V.add a b) = b := by
  rw [← V.add_assoc, V.add_self, V.zero_add]

theorem eq_add_of_add_eq' (V : F2Vec) {x y z : V.Carrier} (h : V.add x y = z) :
    x = V.add z y := by
  rw [← h, V.add_assoc x y y, V.add_self, vadd_zero']

theorem dh_eq {H A : DGMod} (S : SDR H A) (u : A.V.Carrier) :
    A.d.toFun (S.h.toFun u) =
      A.V.add (A.V.add u (S.i.f.toFun (S.p.f.toFun u))) (S.h.toFun (A.d.toFun u)) :=
  eq_add_of_add_eq' A.V (S.homotopy u).symm

theorem dcup1 (C : Cup1Alg) (a b : C.A.M.V.Carrier) :
    C.A.M.d.toFun (C.cup1 a b) =
      C.A.M.V.add (C.A.M.V.add (C.A.mul a b) (C.A.mul b a))
        (C.A.M.V.add (C.cup1 (C.A.M.d.toFun a) b) (C.cup1 a (C.A.M.d.toFun b))) :=
  eq_add_of_add_eq' C.A.M.V (C.cup1_boundary a b)

theorem acS (V : F2Vec) (t1 t2 t3 t4 t5 t6 t7 t8 t9 : V.Carrier) :
    V.add (V.add (V.add (V.add (V.add t1 t2) (V.add t3 t4)) t5)
      (V.add t6 (V.add (V.add t1 t7) (V.add t8 t9))))
      (V.add (V.add t3 t6) (V.add (V.add t4 t8) (V.add t5 t9))) = V.add t2 t7 := by
  simp only [vadd_comm', vadd_assoc', vadd_left_comm', vadd_self', vadd_self_left',
    vzero_add', vadd_zero']

theorem acC (V : F2Vec) (a1 a2 c1 c2 h1 h2 h3 h4 : V.Carrier) :
    V.add (V.add (V.add (V.add a1 a2) (V.add c1 c2))
      (V.add (V.add (V.add a1 a1) (V.add h1 h2)) (V.add (V.add a2 a2) (V.add h3 h4))))
      (V.add (V.add c1 (V.add h1 h4)) (V.add c2 (V.add h2 h3))) = V.add a1 a2 := by
  simp only [vadd_comm', vadd_assoc', vadd_left_comm', vadd_self', vadd_self_left',
    vzero_add', vadd_zero']

theorem stasheff (A : DGAlg) (H : DGMod) (S : SDR H A.M) (x y z : H.V.Carrier) :
    H.V.add (H.d.toFun (transM3 S x y z))
      (H.V.add (transM3 S (H.d.toFun x) y z)
        (H.V.add (transM3 S x (H.d.toFun y) z) (transM3 S x y (H.d.toFun z)))) =
    H.V.add (transM2 S (transM2 S x y) z) (transM2 S x (transM2 S y z)) := by
  simp only [transM3, transM2, H.d.map_add, S.p.comm, S.i.comm, dh_eq, A.leibniz, A.mul_add_left,
    A.mul_add_right, A.mul_assoc, S.p.f.map_add, S.h.map_add, S.i.f.map_add, A.M.d.map_add,
    S.pi_id]
  exact acS _ _ _ _ _ _ _ _ _ _

theorem obstruction (C D : Cup1Alg) (hD : IsStrictComm D) (hQ : Nonempty (Cup1QuasiIso C D))
    (x : C.A.M.V.Carrier) (hx : IsCocycle C.A.M x) : IsCoboundary C.A.M (C.cup1 x x) := by
  obtain ⟨Q⟩ := hQ
  have h1 := Q.preserves_sq1 x hx
  have hz := hD (Q.φ.f.toFun x) (Q.φ.f.toFun x)
  simp only [Cohomologous, hz, vadd_zero'] at h1
  have hc : IsCocycle C.A.M (C.cup1 x x) := by
    unfold IsCocycle at hx ⊢
    simp only [dcup1, hx, C.cup1_zero_left, C.cup1_zero_right, vadd_self', vadd_zero']
  exact Q.qiso.1 _ hc h1

def B2 : F2Vec where
  Carrier := Bool
  zero := false
  add := Bool.xor
  add_assoc := fun (a b c : Bool) => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun (a b : Bool) => by cases a <;> cases b <;> rfl
  zero_add := fun (a : Bool) => by cases a <;> rfl
  add_self := fun (a : Bool) => by cases a <;> rfl

def Z2 : F2Lin B2 B2 where
  toFun := fun _ => false
  map_zero := rfl
  map_add := fun _ _ => rfl

def Id2 : F2Lin B2 B2 where
  toFun := fun a => a
  map_zero := rfl
  map_add := fun _ _ => rfl

def M2 : DGMod where
  V := B2
  d := Z2
  d_sq := fun _ => rfl

def A2 : DGAlg where
  M := M2
  mul := fun _ _ => false
  mul_zero_left := fun _ => rfl
  mul_zero_right := fun _ => rfl
  mul_add_left := fun _ _ _ => rfl
  mul_add_right := fun _ _ _ => rfl
  mul_assoc := fun _ _ _ => rfl
  leibniz := fun _ _ => rfl

def C2 : Cup1Alg where
  A := A2
  cup1 := fun (a b : Bool) => a && b
  cup1_zero_left := fun (b : Bool) => by cases b <;> rfl
  cup1_zero_right := fun (a : Bool) => by cases a <;> rfl
  cup1_add_left := fun (a1 a2 b : Bool) => by cases a1 <;> cases a2 <;> cases b <;> rfl
  cup1_add_right := fun (a b1 b2 : Bool) => by cases a <;> cases b1 <;> cases b2 <;> rfl
  cup1_boundary := fun (a b : Bool) => by cases a <;> cases b <;> rfl

def S2 : SDR M2 C2.A.M where
  i := ⟨Id2, fun _ => rfl⟩
  p := ⟨Id2, fun _ => rfl⟩
  h := Z2
  pi_id := fun _ => rfl
  homotopy := fun (a : Bool) => by cases a <;> rfl

end OMA.P_mo_414391

open OMA.P_mo_414391

theorem OMA.solution : type_of% @OMA.S_mo_414391.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A H S
    refine ⟨fun x y => ?_, stasheff A H S, fun hd x y z => ?_⟩
    · simp only [transM2, H.d.map_add, S.p.comm, S.i.comm, A.leibniz, S.p.f.map_add]
    · have e := stasheff A H S x y z
      simp only [hd, transM3, S.i.f.map_zero, A.mul_zero_left, A.mul_zero_right,
        S.h.map_zero, S.p.f.map_zero, vadd_zero', vzero_add'] at e
      have e2 := eq_add_of_add_eq' H.V e.symm
      rw [vzero_add'] at e2
      exact e2
  · intro C H S
    refine ⟨fun x y => ?_, fun x hx => ⟨?_, ?_⟩⟩
    · simp only [transCup1, transM2, H.d.map_add, S.p.comm, S.i.comm, dh_eq, dcup1, C.A.leibniz,
        C.A.mul_add_left, C.A.mul_add_right, C.cup1_add_left, C.cup1_add_right,
        S.p.f.map_add, S.h.map_add, S.i.f.map_add, C.A.M.d.map_add, S.pi_id]
      exact acC _ _ _ _ _ _ _ _ _
    · unfold IsCocycle at hx ⊢
      simp only [transCup1, H.d.map_add, S.p.comm, S.i.comm, dh_eq, dcup1, C.A.leibniz, hx,
        S.i.f.map_zero, C.cup1_zero_left, C.cup1_zero_right, C.A.mul_zero_left,
        C.A.mul_zero_right, S.h.map_zero, S.p.f.map_zero, C.A.M.d.map_zero,
        vadd_self', vzero_add', vadd_zero']
    · unfold IsCocycle at hx
      unfold Cohomologous IsCoboundary
      refine ⟨S.h.toFun (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)), ?_⟩
      simp only [transCup1, dh_eq, dcup1, S.i.comm, hx, S.i.f.map_zero, C.cup1_zero_left,
        C.cup1_zero_right, S.h.map_zero, S.p.f.map_zero, C.A.M.d.map_zero,
        S.p.f.map_add, S.i.f.map_add, S.h.map_add, vadd_self', vzero_add', vadd_zero']
      exact vadd_comm' _ _ _
  · exact obstruction
  · refine ⟨C2, M2, S2, true, fun _ => rfl, rfl, ?_, ?_⟩
    · intro h
      change true = false at h
      exact Bool.noConfusion h
    · intro D hD hQ
      obtain ⟨y, hy⟩ := obstruction C2 D hD hQ true rfl
      change false = true at hy
      exact Bool.noConfusion hy
