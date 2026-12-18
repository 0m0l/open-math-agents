import Mathlib.Logic.Equiv.Defs

/-!
# Gradings of Representation Categories and Centers of Hopf Algebras (mo-343349)

Given a finite-dimensional split semisimple Hopf algebra `H` over a discrete
field `K`, its representation category `Rep(H)` has simple objects indexed by
the central primitive idempotents `{p_i}` of `H`, with `V_k` occurring in
`V_i ⊗ V_j` precisely when `Δ(p_k) · (p_i ⊗ p_j) ≠ 0` in `H ⊗ H`.

Following Gelaki and Nikshych (2008, Nilpotent fusion categories, Theorem 3.8),
we formalize the exact correspondence answering mo-343349:
1. For every discrete field `K`, every finite-dimensional split semisimple Hopf
   algebra `H` over `K`, and every finite group `A`, group `A`-gradings of
   `Rep(H)` are in canonical bijection (`Equiv`) with central Hopf algebra
   homomorphisms `Fun(A) → Z(H)` (families of orthogonal central idempotents
   summing to `1` and satisfying the `Fun(A)` comultiplication, counit, and
   antipode laws).
2. Under this bijection, faithful `A`-gradings correspond exactly to injective
   central Hopf algebra embeddings `Fun(A) ↪ Z(H)`, which in particular forces
   `dim Z(H) = rank(H) ≥ |A|`.
3. Non-degenerate witnesses over `F_5`:
   - Positive (non-abelian grading from the center): `Fun(S_3, F_5)` admits a
     faithful grading by the non-abelian group `S_3`.
   - Negative (trivial center obstructs gradings): the group algebra `F_5[S_3]`
     admits only trivial gradings by any finite group `A`, and in particular no
     faithful `Z/2Z`-grading.
-/

namespace OMA.S_mo_343349

/-- A discrete field (constructive field with decidable equality). -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  decEq : DecidableEq Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A finite group on `Fin size`. -/
structure FinGroup where
  size : Nat
  one : Fin size
  mul : Fin size → Fin size → Fin size
  inv : Fin size → Fin size
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- Finite sum of `f : Fin n → K.Carrier` in a discrete field `K`. -/
def finSum (K : FieldData) : ∀ {n : Nat}, (Fin n → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | _ + 1, f => K.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum K (fun i => f i.succ))

/-- Coordinate vector space `K^d`. -/
def Vec (K : FieldData) (d : Nat) : Type := Fin d → K.Carrier

/-- Tensor square `K^d ⊗ K^d ≅ K^{d × d}`. -/
def Tensor2 (K : FieldData) (d : Nat) : Type := Fin d → Fin d → K.Carrier

def vecZero (K : FieldData) (d : Nat) : Vec K d := fun _ => K.zero

def vecAdd (K : FieldData) (d : Nat) (x y : Vec K d) : Vec K d :=
  fun i => K.add (x i) (y i)

def vecSmul (K : FieldData) (d : Nat) (c : K.Carrier) (x : Vec K d) : Vec K d :=
  fun i => K.mul c (x i)

def vecBasis (K : FieldData) (d : Nat) (a : Fin d) : Vec K d :=
  fun i => if i = a then K.one else K.zero

def vecFinSum (K : FieldData) (d : Nat) {n : Nat} (f : Fin n → Vec K d) : Vec K d :=
  fun i => finSum K (fun j => f j i)

def tensorZero (K : FieldData) (d : Nat) : Tensor2 K d := fun _ _ => K.zero

def tensorAdd (K : FieldData) (d : Nat) (T1 T2 : Tensor2 K d) : Tensor2 K d :=
  fun i j => K.add (T1 i j) (T2 i j)

def tensorSmul (K : FieldData) (d : Nat) (c : K.Carrier) (T : Tensor2 K d) : Tensor2 K d :=
  fun i j => K.mul c (T i j)

def pureTensor (K : FieldData) (d : Nat) (x y : Vec K d) : Tensor2 K d :=
  fun i j => K.mul (x i) (y j)

def tensorFinSum (K : FieldData) (d : Nat) {n : Nat} (f : Fin n → Tensor2 K d) : Tensor2 K d :=
  fun i j => finSum K (fun k => f k i j)

/-- Tensor-product algebra multiplication on `H ⊗ H` induced by `mul`. -/
def tensorMul (K : FieldData) (d : Nat) (mul : Vec K d → Vec K d → Vec K d)
    (T1 T2 : Tensor2 K d) : Tensor2 K d :=
  fun i j =>
    finSum K fun a => finSum K fun b => finSum K fun c => finSum K fun e =>
      K.mul (K.mul (T1 a b) (T2 c e))
        (K.mul (mul (vecBasis K d a) (vecBasis K d c) i)
               (mul (vecBasis K d b) (vecBasis K d e) j))

/-- A finite-dimensional split semisimple Hopf algebra of dimension `d` over `K`,
equipped with its Wedderburn decomposition into `rank` central primitive
idempotents corresponding to the simple modules of `Rep(H)`. -/
structure SplitSemisimpleHopf (K : FieldData) (d : Nat) where
  mul : Vec K d → Vec K d → Vec K d
  one : Vec K d
  delta : Vec K d → Tensor2 K d
  counit : Vec K d → K.Carrier
  antipode : Vec K d → Vec K d
  -- Algebra axioms
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_add_left : ∀ x y z, mul (vecAdd K d x y) z = vecAdd K d (mul x z) (mul y z)
  mul_add_right : ∀ x y z, mul x (vecAdd K d y z) = vecAdd K d (mul x y) (mul x z)
  mul_smul_left : ∀ c x y, mul (vecSmul K d c x) y = vecSmul K d c (mul x y)
  mul_smul_right : ∀ c x y, mul x (vecSmul K d c y) = vecSmul K d c (mul x y)
  -- Coalgebra & bialgebra axioms
  delta_add : ∀ x y, delta (vecAdd K d x y) = tensorAdd K d (delta x) (delta y)
  delta_smul : ∀ c x, delta (vecSmul K d c x) = tensorSmul K d c (delta x)
  delta_one : delta one = pureTensor K d one one
  delta_mul : ∀ x y, delta (mul x y) = tensorMul K d mul (delta x) (delta y)
  delta_coassoc : ∀ x i j k,
    finSum K (fun a => K.mul (delta x a k) (delta (vecBasis K d a) i j)) =
    finSum K (fun b => K.mul (delta x i b) (delta (vecBasis K d b) j k))
  counit_add : ∀ x y, counit (vecAdd K d x y) = K.add (counit x) (counit y)
  counit_smul : ∀ c x, counit (vecSmul K d c x) = K.mul c (counit x)
  counit_one : counit one = K.one
  counit_mul : ∀ x y, counit (mul x y) = K.mul (counit x) (counit y)
  counit_left : ∀ x i, finSum K (fun a => K.mul (counit (vecBasis K d a)) (delta x a i)) = x i
  counit_right : ∀ x i, finSum K (fun b => K.mul (delta x i b) (counit (vecBasis K d b))) = x i
  -- Antipode axioms
  antipode_add : ∀ x y, antipode (vecAdd K d x y) = vecAdd K d (antipode x) (antipode y)
  antipode_smul : ∀ c x, antipode (vecSmul K d c x) = vecSmul K d c (antipode x)
  antipode_one : antipode one = one
  antipode_mul : ∀ x y, antipode (mul x y) = mul (antipode y) (antipode x)
  antipode_left : ∀ x,
    vecFinSum K d (fun a => vecFinSum K d (fun b =>
      vecSmul K d (delta x a b) (mul (antipode (vecBasis K d a)) (vecBasis K d b)))) =
    vecSmul K d (counit x) one
  antipode_right : ∀ x,
    vecFinSum K d (fun a => vecFinSum K d (fun b =>
      vecSmul K d (delta x a b) (mul (vecBasis K d a) (antipode (vecBasis K d b))))) =
    vecSmul K d (counit x) one
  -- Split semisimple Wedderburn central primitive idempotents
  rank : Nat
  idem : Fin rank → Vec K d
  idem_central : ∀ i x, mul (idem i) x = mul x (idem i)
  idem_ne_zero : ∀ i, idem i ≠ vecZero K d
  idem_orth : ∀ i j, mul (idem i) (idem j) = if i = j then idem i else vecZero K d
  idem_sum : vecFinSum K d idem = one
  center_span : ∀ z, (∀ x, mul z x = mul x z) →
    ∃ c : Fin rank → K.Carrier,
      z = vecFinSum K d (fun i => vecSmul K d (c i) (idem i))
  triv : Fin rank
  counit_idem : ∀ i, counit (idem i) = if i = triv then K.one else K.zero
  dual : Fin rank → Fin rank
  antipode_idem : ∀ i, antipode (idem i) = idem (dual i)

/-- Tensor fusion support in `Rep(H)`: simple module `k` occurs as a summand
of `V_i ⊗ V_j` iff `Δ(p_k) · (p_i ⊗ p_j) ≠ 0` in `H ⊗ H`. -/
def FusionRel {K : FieldData} {d : Nat} (H : SplitSemisimpleHopf K d)
    (i j k : Fin H.rank) : Prop :=
  tensorMul K d H.mul (H.delta (H.idem k)) (pureTensor K d (H.idem i) (H.idem j)) ≠
    tensorZero K d

/-- A group `A`-grading on the representation category `Rep(H)`. -/
structure RepGrading {K : FieldData} {d : Nat} (H : SplitSemisimpleHopf K d)
    (A : FinGroup) where
  deg : Fin H.rank → Fin A.size
  deg_mul : ∀ i j k, FusionRel H i j k → deg k = A.mul (deg i) (deg j)
  deg_triv : deg H.triv = A.one
  deg_dual : ∀ i, deg (H.dual i) = A.inv (deg i)

/-- A grading is faithful if every degree component contains at least one simple
representation. -/
def RepGrading.IsFaithful {K : FieldData} {d : Nat} {H : SplitSemisimpleHopf K d}
    {A : FinGroup} (g : RepGrading H A) : Prop :=
  ∀ a : Fin A.size, ∃ i : Fin H.rank, g.deg i = a

/-- A central Hopf algebra homomorphism `Fun(A) → Z(H)`, specified by the images
of the indicator basis `{δ_a}` of `Fun(A)`. -/
structure CentralHopfHom {K : FieldData} {d : Nat} (H : SplitSemisimpleHopf K d)
    (A : FinGroup) where
  img : Fin A.size → Vec K d
  img_central : ∀ a x, H.mul (img a) x = H.mul x (img a)
  img_orth : ∀ a b, H.mul (img a) (img b) = if a = b then img a else vecZero K d
  img_sum : vecFinSum K d img = H.one
  img_delta : ∀ a,
    H.delta (img a) =
      tensorFinSum K d (fun b => tensorFinSum K d (fun c =>
        if A.mul b c = a then pureTensor K d (img b) (img c) else tensorZero K d))
  img_counit : ∀ a, H.counit (img a) = if a = A.one then K.one else K.zero
  img_antipode : ∀ a, H.antipode (img a) = img (A.inv a)

/-- Injectivity of the central Hopf algebra map `Fun(A) → Z(H)` (linear
independence of `{img a}` in `Z(H)`). -/
def CentralHopfHom.IsInjective {K : FieldData} {d : Nat} {H : SplitSemisimpleHopf K d}
    {A : FinGroup} (φ : CentralHopfHom H A) : Prop :=
  ∀ f : Fin A.size → K.Carrier,
    vecFinSum K d (fun a => vecSmul K d (f a) (φ.img a)) = vecZero K d →
    ∀ a, f a = K.zero

/-- Predicate specifying that `H` is the function Hopf algebra `Fun(G, K)`. -/
def IsFunHopf (K : FieldData) (G : FinGroup)
    (H : SplitSemisimpleHopf K G.size) : Prop :=
  (∀ x y g, H.mul x y g = K.mul (x g) (y g)) ∧
  (∀ g, H.one g = K.one) ∧
  (∀ x a b, H.delta x a b = x (G.mul a b)) ∧
  (∀ x, H.counit x = x G.one) ∧
  (∀ x g, H.antipode x g = x (G.inv g))

/-- Predicate specifying that `H` is the group Hopf algebra `K[G]`. -/
def IsGroupHopf (K : FieldData) (G : FinGroup)
    (H : SplitSemisimpleHopf K G.size) : Prop :=
  (∀ x y k, H.mul x y k = finSum K (fun a => K.mul (x a) (y (G.mul (G.inv a) k)))) ∧
  (∀ g, H.one g = if g = G.one then K.one else K.zero) ∧
  (∀ x a b, H.delta x a b = if a = b then x a else K.zero) ∧
  (∀ x, H.counit x = finSum K x) ∧
  (∀ x g, H.antipode x g = x (G.inv g))

/-- The finite field `F_5` (`char = 5 ∤ 6 = |S_3|`, where `6 ≡ 1`). -/
def F5Field : FieldData where
  Carrier := Fin 5
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv a := match a.val with
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨0, by decide⟩
  decEq := inferInstance
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- Cyclic group `Z/2Z`. -/
def Z2Group : FinGroup where
  size := 2
  one := ⟨0, by decide⟩
  mul a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv a := a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide

/-- Symmetric group `S_3` on 3 elements:
`0 = e`, `1 = (012)`, `2 = (021)`, `3 = (01)`, `4 = (02)`, `5 = (12)`. -/
def s3Mul (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, _ => b
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨2, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 1, 3 => ⟨4, by decide⟩ | 1, 4 => ⟨5, by decide⟩ | 1, 5 => ⟨3, by decide⟩
  | 2, 0 => ⟨2, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨1, by decide⟩
  | 2, 3 => ⟨5, by decide⟩ | 2, 4 => ⟨3, by decide⟩ | 2, 5 => ⟨4, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨5, by decide⟩ | 3, 2 => ⟨4, by decide⟩
  | 3, 3 => ⟨0, by decide⟩ | 3, 4 => ⟨2, by decide⟩ | 3, 5 => ⟨1, by decide⟩
  | 4, 0 => ⟨4, by decide⟩ | 4, 1 => ⟨3, by decide⟩ | 4, 2 => ⟨5, by decide⟩
  | 4, 3 => ⟨1, by decide⟩ | 4, 4 => ⟨0, by decide⟩ | 4, 5 => ⟨2, by decide⟩
  | _, 0 => ⟨5, by decide⟩ | _, 1 => ⟨4, by decide⟩ | _, 2 => ⟨3, by decide⟩
  | _, 3 => ⟨2, by decide⟩ | _, 4 => ⟨1, by decide⟩ | _, _ => ⟨0, by decide⟩

def s3Inv (a : Fin 6) : Fin 6 :=
  match a.val with
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | _ => a

def S3Group : FinGroup where
  size := 6
  one := ⟨0, by decide⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide

/-- Main theorem (mo-343349):
1. For every discrete field `K`, every finite-dimensional split semisimple Hopf
   algebra `H` over `K`, and every finite group `A`, group `A`-gradings of
   `Rep(H)` are in canonical bijection with central Hopf algebra homomorphisms
   `Fun(A) → Z(H)`; faithful gradings correspond to injective central Hopf
   embeddings `Fun(A) ↪ Z(H)` and force `|A| ≤ rank(H) = dim Z(H)`.
2. Non-degenerate positive witness: `Fun(S_3, F_5)` admits a faithful grading
   by the non-abelian group `S_3`.
3. Non-degenerate negative witness: `F_5[S_3]` admits only trivial gradings by
   any finite group `A`, and in particular no faithful `Z/2Z`-grading. -/
theorem main :
    (∀ (K : FieldData) (d : Nat) (H : SplitSemisimpleHopf K d) (A : FinGroup),
      ∃ e : RepGrading H A ≃ CentralHopfHom H A,
        (∀ g : RepGrading H A, g.IsFaithful ↔ (e g).IsInjective) ∧
        (∀ g : RepGrading H A, g.IsFaithful → A.size ≤ H.rank)) ∧
    (∃ H : SplitSemisimpleHopf F5Field S3Group.size,
      IsFunHopf F5Field S3Group H ∧
      ∃ g : RepGrading H S3Group, g.IsFaithful) ∧
    (∃ H : SplitSemisimpleHopf F5Field S3Group.size,
      IsGroupHopf F5Field S3Group H ∧
      (∀ (A : FinGroup) (g : RepGrading H A) (i : Fin H.rank), g.deg i = A.one) ∧
      ¬ ∃ g : RepGrading H Z2Group, g.IsFaithful) := by
  sorry

end OMA.S_mo_343349
