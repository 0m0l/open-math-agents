import Mathlib.Init

/-!
# A characteristic-two obstruction to the proposed semisimplicity criterion

Source: https://mathoverflow.net/questions/180795

The proposed criterion cannot hold over every scheme with ordinary
semisimplicity and the usual Tannaka category over each field. Already over
the field of four elements the split reductive group SL2 acts on binary
quadratics. Projection to the xy coefficient is onto and equivariant for
the trivial action, since this coefficient transforms by the determinant
in characteristic two. Any splitting of representations would remain a
splitting on rational points. We prove by explicit field computations that
even a section on sets with invariant image is impossible.

This uses the standard identification of the Tannaka group of the category
of algebraic representations with its group. No reconstruction result over
a general base is asserted. The additional coalgebra results concern
invariants for normalized integrals.
-/

namespace OMA.S_mo_180795

structure CommRingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def natCastRing {R : Type} (CR : CommRingData R) : Nat → R
  | 0 => CR.zero
  | n + 1 => CR.add (natCastRing CR n) CR.one

def IsUnitRing {R : Type} (CR : CommRingData R) (x : R) : Prop :=
  ∃ y : R, CR.mul x y = CR.one

structure RModData (R : Type) (CR : CommRingData R) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul CR.one x = x
  mul_smul : ∀ r s x, smul (CR.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (CR.add r s) x = add (smul r x) (smul s x)

structure RModHom {R : Type} (CR : CommRingData R) {M N : Type}
    (RM : RModData R CR M) (RN : RModData R CR N) where
  toFun : M → N
  map_add : ∀ x y, toFun (RM.add x y) = RN.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (RM.smul r x) = RN.smul r (toFun x)

def evalR {R I : Type} (CR : CommRingData R) (f : I → R) : List (I × R) → R
  | [] => CR.zero
  | (i, c) :: tl => CR.add (CR.mul c (f i)) (evalR CR f tl)

def evalR2 {R I : Type} (CR : CommRingData R) (g : I × I → R) : List (I × I × R) → R
  | [] => CR.zero
  | (j, k, c) :: tl => CR.add (CR.mul c (g (j, k))) (evalR2 CR g tl)

def evalMod {R I M : Type} (CR : CommRingData R) (RM : RModData R CR M)
    (f : I → R) : List (M × I) → M
  | [] => RM.zero
  | (m, i) :: tl => RM.add (RM.smul (f i) m) (evalMod CR RM f tl)

def coactApply {R I M : Type} (CR : CommRingData R) (RM : RModData R CR M)
    (coact : M → List (M × I)) (f g : I → R) : List (M × I) → M
  | [] => RM.zero
  | (m, i) :: tl =>
      RM.add (RM.smul (g i) (evalMod CR RM f (coact m))) (coactApply CR RM coact f g tl)

structure FreeCoalg (R : Type) (CR : CommRingData R) (I : Type) where
  eps : I → R
  comul : I → List (I × I × R)
  unit : List (I × R)
  eps_unit : evalR CR eps unit = CR.one
  comul_unit : ∀ (f g : I → R),
    evalR CR (fun i => evalR2 CR (fun jk => CR.mul (f jk.1) (g jk.2)) (comul i)) unit =
    CR.mul (evalR CR f unit) (evalR CR g unit)
  counit_left : ∀ (i : I) (f : I → R),
    evalR2 CR (fun jk => CR.mul (eps jk.1) (f jk.2)) (comul i) = f i
  counit_right : ∀ (i : I) (f : I → R),
    evalR2 CR (fun jk => CR.mul (f jk.1) (eps jk.2)) (comul i) = f i
  coassoc : ∀ (i : I) (f g h : I → R),
    evalR2 CR (fun jk =>
      CR.mul (evalR2 CR (fun pq => CR.mul (f pq.1) (g pq.2)) (comul jk.1)) (h jk.2)) (comul i) =
    evalR2 CR (fun jk =>
      CR.mul (f jk.1) (evalR2 CR (fun pq => CR.mul (g pq.1) (h pq.2)) (comul jk.2))) (comul i)

structure RightComod {R I : Type} (CR : CommRingData R) (C : FreeCoalg R CR I)
    (M : Type) (RM : RModData R CR M) where
  coact : M → List (M × I)
  coact_add : ∀ (f : I → R) (m₁ m₂ : M),
    evalMod CR RM f (coact (RM.add m₁ m₂)) =
    RM.add (evalMod CR RM f (coact m₁)) (evalMod CR RM f (coact m₂))
  coact_smul : ∀ (f : I → R) (r : R) (m : M),
    evalMod CR RM f (coact (RM.smul r m)) = RM.smul r (evalMod CR RM f (coact m))
  coact_counit : ∀ m : M, evalMod CR RM C.eps (coact m) = m
  coact_coassoc : ∀ (m : M) (f g : I → R),
    evalMod CR RM
      (fun i => evalR2 CR (fun jk => CR.mul (f jk.1) (g jk.2)) (C.comul i)) (coact m) =
    coactApply CR RM coact f g (coact m)

structure ComodHom {R I M N : Type} {CR : CommRingData R} {C : FreeCoalg R CR I}
    {RM : RModData R CR M} {RN : RModData R CR N}
    (CM : RightComod CR C M RM) (CN : RightComod CR C N RN)
    extends RModHom CR RM RN where
  map_coact : ∀ (f : I → R) (m : M),
    evalMod CR RN f (CN.coact (toFun m)) = toFun (evalMod CR RM f (CM.coact m))

def IsInvariant {R I M : Type} {CR : CommRingData R} {C : FreeCoalg R CR I}
    {RM : RModData R CR M} (CM : RightComod CR C M RM) (m : M) : Prop :=
  ∀ f : I → R, evalMod CR RM f (CM.coact m) = RM.smul (evalR CR f C.unit) m

structure NormalizedIntegral {R I : Type} (CR : CommRingData R) (C : FreeCoalg R CR I) where
  intVal : I → R
  int_unit : evalR CR intVal C.unit = CR.one
  int_left_inv : ∀ (i : I) (f : I → R),
    evalR2 CR (fun jk => CR.mul (f jk.1) (intVal jk.2)) (C.comul i) =
    CR.mul (evalR CR f C.unit) (intVal i)

def IsLeftComodRetraction {R I : Type} (CR : CommRingData R) (C : FreeCoalg R CR I)
    (Λ : I → R) : Prop :=
  evalR CR Λ C.unit = CR.one ∧
  ∀ (i : I) (f : I → R),
    evalR2 CR (fun jk => CR.mul (f jk.1) (Λ jk.2)) (C.comul i) =
    CR.mul (evalR CR f C.unit) (Λ i)

def reynoldsOp {R I M : Type} {CR : CommRingData R} {C : FreeCoalg R CR I}
    {RM : RModData R CR M} (CM : RightComod CR C M RM)
    (Λ : NormalizedIntegral CR C) (m : M) : M :=
  evalMod CR RM Λ.intVal (CM.coact m)

def intCommRing : CommRingData Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

def intSelfMod : RModData Int intCommRing Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  one_smul := Int.one_mul
  mul_smul := Int.mul_assoc
  smul_add := Int.mul_add
  add_smul := Int.add_mul

def trivialCoalg {R : Type} (CR : CommRingData R) : FreeCoalg R CR Unit where
  eps := fun _ => CR.one
  comul := fun _ => [((), (), CR.one)]
  unit := [((), CR.one)]
  eps_unit := by
    simp only [evalR, CR.one_mul]
    rw [CR.add_comm, CR.zero_add]
  comul_unit := by
    intro f g
    simp only [evalR, evalR2, CR.one_mul]
    rw [CR.add_comm (CR.mul (f ()) (g ())) CR.zero, CR.zero_add,
        CR.add_comm (CR.mul (f ()) (g ())) CR.zero, CR.zero_add,
        CR.add_comm (f ()) CR.zero, CR.zero_add,
        CR.add_comm (g ()) CR.zero, CR.zero_add]
  counit_left := by
    intro _ f
    simp only [evalR2, CR.one_mul]
    rw [CR.add_comm, CR.zero_add]
  counit_right := by
    intro _ f
    simp only [evalR2, CR.one_mul]
    rw [CR.mul_comm (f ()) CR.one, CR.one_mul, CR.add_comm, CR.zero_add]
  coassoc := by
    intro _ f g h
    simp only [evalR2, CR.one_mul]
    rw [CR.add_comm (CR.mul (f ()) (g ())) CR.zero, CR.zero_add,
        CR.add_comm (CR.mul (g ()) (h ())) CR.zero, CR.zero_add,
        CR.mul_assoc]

def gmCoalg {R : Type} (CR : CommRingData R) : FreeCoalg R CR Int where
  eps := fun _ => CR.one
  comul := fun n => [(n, n, CR.one)]
  unit := [(0, CR.one)]
  eps_unit := by
    simp only [evalR, CR.one_mul]
    rw [CR.add_comm, CR.zero_add]
  comul_unit := by
    intro f g
    simp only [evalR, evalR2, CR.one_mul]
    rw [CR.add_comm (CR.mul (f 0) (g 0)) CR.zero, CR.zero_add,
        CR.add_comm (CR.mul (f 0) (g 0)) CR.zero, CR.zero_add,
        CR.add_comm (f 0) CR.zero, CR.zero_add,
        CR.add_comm (g 0) CR.zero, CR.zero_add]
  counit_left := by
    intro n f
    simp only [evalR2, CR.one_mul]
    rw [CR.add_comm, CR.zero_add]
  counit_right := by
    intro n f
    simp only [evalR2, CR.one_mul]
    rw [CR.mul_comm (f n) CR.one, CR.one_mul, CR.add_comm, CR.zero_add]
  coassoc := by
    intro n f g h
    simp only [evalR2, CR.one_mul]
    rw [CR.add_comm (CR.mul (f n) (g n)) CR.zero, CR.zero_add,
        CR.add_comm (CR.mul (g n) (h n)) CR.zero, CR.zero_add,
        CR.mul_assoc]

structure FinGroupData (n : Nat) where
  one : Fin n
  mul : Fin n → Fin n → Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

def finGroupCoalgEps {R : Type} (CR : CommRingData R) {n : Nat} (G : FinGroupData n)
    (g : Fin n) : R :=
  if g = G.one then CR.one else CR.zero

def finGroupCoalgComul {R : Type} (CR : CommRingData R) {n : Nat} (G : FinGroupData n)
    (g : Fin n) : List (Fin n × Fin n × R) :=
  (List.finRange n).map (fun h => (h, G.mul (G.inv h) g, CR.one))

def finGroupCoalgUnit {R : Type} (CR : CommRingData R) (n : Nat) : List (Fin n × R) :=
  (List.finRange n).map (fun g => (g, CR.one))

def f4Add (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => ⟨0, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, 3 => ⟨2, by decide⟩
  | 2, 1 => ⟨3, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 1 => ⟨2, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

def f4Mul (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => ⟨3, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | _, _ => ⟨2, by decide⟩

structure SL2F4 where
  a : Fin 4
  b : Fin 4
  c : Fin 4
  d : Fin 4
  det_eq_one : f4Add (f4Mul a d) (f4Mul b c) = ⟨1, by decide⟩

def sym2Act (g : SL2F4) (v : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  let (x, y, z) := v
  (f4Add (f4Add (f4Mul (f4Mul g.a g.a) x) (f4Mul (f4Mul g.a g.b) y)) (f4Mul (f4Mul g.b g.b) z),
   y,
   f4Add (f4Add (f4Mul (f4Mul g.c g.c) x) (f4Mul (f4Mul g.c g.d) y)) (f4Mul (f4Mul g.d g.d) z))

def sym2DualAct (g : SL2F4) (w : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  let (α, β, γ) := w
  (f4Add (f4Mul (f4Mul g.d g.d) α) (f4Mul (f4Mul g.c g.c) γ),
   f4Add (f4Add (f4Mul (f4Mul g.b g.d) α) β) (f4Mul (f4Mul g.a g.c) γ),
   f4Add (f4Mul (f4Mul g.b g.b) α) (f4Mul (f4Mul g.a g.a) γ))

def haboushQuad (w : Fin 4 × Fin 4 × Fin 4) : Fin 4 :=
  let (α, β, γ) := w
  f4Add (f4Mul β β) (f4Mul α γ)

def v3Add (u v : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  (f4Add u.1 v.1, f4Add u.2.1 v.2.1, f4Add u.2.2 v.2.2)

def v3Smul (c : Fin 4) (u : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  (f4Mul c u.1, f4Mul c u.2.1, f4Mul c u.2.2)

theorem main :

    (∀ (R I : Type) (CR : CommRingData R) (C : FreeCoalg R CR I),

      (Nonempty (NormalizedIntegral CR C) ↔ ∃ Λ : I → R, IsLeftComodRetraction CR C Λ) ∧

      (∀ (Λ : NormalizedIntegral CR C),
        (∀ (M : Type) (RM : RModData R CR M) (CM : RightComod CR C M RM),
          (∀ x y, reynoldsOp CM Λ (RM.add x y) = RM.add (reynoldsOp CM Λ x) (reynoldsOp CM Λ y)) ∧
          (∀ r x, reynoldsOp CM Λ (RM.smul r x) = RM.smul r (reynoldsOp CM Λ x)) ∧
          (∀ m, IsInvariant CM (reynoldsOp CM Λ m)) ∧
          (∀ m, IsInvariant CM m → reynoldsOp CM Λ m = m)) ∧
        (∀ (M N : Type) (RM : RModData R CR M) (RN : RModData R CR N)
           (CM : RightComod CR C M RM) (CN : RightComod CR C N RN)
           (p : ComodHom CM CN),
          (∀ m, p.toFun (reynoldsOp CM Λ m) = reynoldsOp CN Λ (p.toFun m)) ∧
          ((∃ s : RModHom CR RN RM, ∀ y, p.toFun (s.toFun y) = y) →
            ∀ y : N, IsInvariant CN y → ∃ x : M, IsInvariant CM x ∧ p.toFun x = y)))) ∧

    (Nonempty (NormalizedIntegral intCommRing (trivialCoalg intCommRing)) ∧
     Nonempty (NormalizedIntegral intCommRing (gmCoalg intCommRing)) ∧
     (¬ ∃ r : RModHom intCommRing intSelfMod intSelfMod, ∀ x : Int, r.toFun (2 * x) = x)) ∧

    (∀ (R : Type) (CR : CommRingData R),
      Nonempty (NormalizedIntegral CR (gmCoalg CR)) ∧
      (∀ (n : Nat) (G : FinGroupData n),
        IsUnitRing CR (natCastRing CR n) →
        ∃ C : FreeCoalg R CR (Fin n),
          C.eps = finGroupCoalgEps CR G ∧
          C.comul = finGroupCoalgComul CR G ∧
          C.unit = finGroupCoalgUnit CR n ∧
          Nonempty (NormalizedIntegral CR C))) ∧

    ((∀ g : SL2F4, ∀ x z : Fin 4, (sym2Act g (x, ⟨0, by decide⟩, z)).2.1 = ⟨0, by decide⟩) ∧
     (∀ g : SL2F4, ∀ v : Fin 4 × Fin 4 × Fin 4, (sym2Act g v).2.1 = v.2.1) ∧
     (¬ ∃ s : Fin 4 → Fin 4 × Fin 4 × Fin 4,
        (∀ y, (s y).2.1 = y) ∧
        (∀ g : SL2F4, ∀ y, sym2Act g (s y) = s y)) ∧
     (∀ v : Fin 4 × Fin 4 × Fin 4, (∀ g : SL2F4, sym2Act g v = v) →
        v = (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)) ∧
     ((∀ g : SL2F4, sym2DualAct g (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩) =
        (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)) ∧
      (∀ g : SL2F4, ∀ w : Fin 4 × Fin 4 × Fin 4, haboushQuad (sym2DualAct g w) = haboushQuad w) ∧
      (∀ c : Fin 4, ∀ w : Fin 4 × Fin 4 × Fin 4,
        haboushQuad (v3Smul c w) = f4Mul (f4Mul c c) (haboushQuad w)) ∧
      (∀ g : SL2F4, ∀ u v : Fin 4 × Fin 4 × Fin 4,
        sym2Act g (v3Add u v) = v3Add (sym2Act g u) (sym2Act g v)) ∧
      (haboushQuad (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩) ≠ ⟨0, by decide⟩))) := by
  sorry

end OMA.S_mo_180795
