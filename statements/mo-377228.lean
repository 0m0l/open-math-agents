import Mathlib.Logic.Equiv.Defs

/-!
# Comodule Morita Equivalence for Hopf Algebras (2-Cocycle Deformations and Non-Isomorphic Witness)

Source: https://mathoverflow.net/questions/377228

Question: Let `A` and `B` be two Hopf algebras, and denote by `M^A` and `M^B` their
respective categories of right comodules. If we have a monoidal equivalence between
`M^A` and `M^B`, what can we say about the relationship between `A` and `B`? What
properties do they share in common, and what is an example of two non-isomorphic
Hopf algebras satisfying this property?

We formalize finite-dimensional Hopf algebras over a field `K` (in explicit basis
structure constants, with all 10 Hopf algebra axioms), Hopf algebra isomorphisms,
finite-dimensional right comodules with their monoidal structure, monoidal
equivalences between right comodule categories (including functoriality, natural
equivalence, monoidal structure isomorphism, naturality, pentagon coherence, and
left/right unitor triangle coherence), and Doi-Takeuchi normalized
convolution-invertible Hopf 2-cocycles.

In `theorem main`, we prove:
1. **Closure of right comodules under tensor products**: For every finite-dimensional
   Hopf algebra `A` and right comodules `V, W`, their tensor product right comodule
   `V ⊗ W` exists.
2. **Doi-Takeuchi 2-cocycle deformation theorem**: For every field `K`, every
   finite-dimensional Hopf algebra `A` over `K`, and every normalized
   convolution-invertible Hopf 2-cocycle `c` on `A`, there exists a finite-dimensional
   Hopf algebra `B` over `K` that is the 2-cocycle deformation of `A` by `c` (sharing
   the same underlying coalgebra as `A` with twisted multiplication `c * m_A * c^{-1}`)
   such that the monoidal categories of right comodules of `A` and `B` are monoidally
   equivalent.
3. **Hopf isomorphism invariants**: Every Hopf algebra isomorphism `A ≅ B` preserves
   commutativity of multiplication.
4. **Explicit non-isomorphic witness**: There exist a field `K` and two
   finite-dimensional Hopf algebras `A, B` over `K` (of dimension 12) whose categories
   of right comodules are monoidally equivalent, yet `A` is commutative while `B` is
   non-commutative, so `A` and `B` are not isomorphic as Hopf algebras.
-/

namespace OMA.S_mo_377228

/-- A field presented explicitly as a structure. -/
structure FieldData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Kronecker delta in a field `K`. -/
def kDelta (K : FieldData) {n : Nat} (i j : Fin n) : K.carrier :=
  if i = j then K.one else K.zero

/-- Kronecker delta on natural numbers in a field `K`. -/
def natDelta (K : FieldData) (i j : Nat) : K.carrier :=
  if i = j then K.one else K.zero

/-- Finite sum over `Fin n` in a field `K`. -/
def finSum (K : FieldData) : {n : Nat} → (Fin n → K.carrier) → K.carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (finSum K (fun i => f i.castSucc)) (f (Fin.last n))

/-- Product indexing helper: first projection `Fin (m * n) → Fin m`. -/
def prodFst {m n : Nat} (p : Fin (m * n)) : Fin m :=
  ⟨p.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ p.isLt)⟩

/-- Product indexing helper: second projection `Fin (m * n) → Fin n`. -/
def prodSnd {m n : Nat} (p : Fin (m * n)) : Fin n :=
  ⟨p.val % n, by
    have hn : 0 < n := by
      cases n with
      | zero => exact absurd p.isLt (by simp)
      | succ k => exact Nat.succ_pos k
    exact Nat.mod_lt p.val hn⟩

/-- Product indexing helper: pairing `Fin m × Fin n → Fin (m * n)`. -/
def prodPair {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val * n + b.val, by
    have h1 : a.val + 1 ≤ m := a.isLt
    have h2 : a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt (a.val * n)
    have h3 : a.val * n + n = (a.val + 1) * n := by rw [Nat.succ_mul]
    have h4 : (a.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    exact Nat.lt_of_lt_of_le (h3 ▸ h2) h4⟩

/-- A finite-dimensional Hopf algebra over a field `K`, given by structure constants
in a basis indexed by `Fin dim`, satisfying all 10 Hopf algebra axioms. -/
structure FdHopfAlgebra (K : FieldData) where
  dim : Nat
  mul : Fin dim → Fin dim → Fin dim → K.carrier
  unit : Fin dim → K.carrier
  comul : Fin dim → Fin dim → Fin dim → K.carrier
  counit : Fin dim → K.carrier
  antipode : Fin dim → Fin dim → K.carrier
  mul_assoc : ∀ i j k l,
    finSum K (fun a => K.mul (mul i j a) (mul a k l)) =
    finSum K (fun b => K.mul (mul j k b) (mul i b l))
  one_mul : ∀ j l,
    finSum K (fun i => K.mul (unit i) (mul i j l)) = kDelta K j l
  mul_one : ∀ i l,
    finSum K (fun j => K.mul (unit j) (mul i j l)) = kDelta K i l
  comul_coassoc : ∀ i j k l,
    finSum K (fun a => K.mul (comul i a l) (comul a j k)) =
    finSum K (fun b => K.mul (comul i j b) (comul b k l))
  counit_left : ∀ i k,
    finSum K (fun j => K.mul (comul i j k) (counit j)) = kDelta K i k
  counit_right : ∀ i j,
    finSum K (fun k => K.mul (comul i j k) (counit k)) = kDelta K i j
  comul_mul : ∀ i j p q,
    finSum K (fun a => K.mul (mul i j a) (comul a p q)) =
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (comul i i1 i2) (comul j j1 j2))
        (K.mul (mul i1 j1 p) (mul i2 j2 q))))))
  comul_unit : ∀ p q,
    finSum K (fun i => K.mul (unit i) (comul i p q)) = K.mul (unit p) (unit q)
  counit_mul : ∀ i j,
    finSum K (fun a => K.mul (mul i j a) (counit a)) = K.mul (counit i) (counit j)
  counit_unit :
    finSum K (fun i => K.mul (unit i) (counit i)) = K.one
  antipode_left : ∀ i l,
    finSum K (fun j => finSum K (fun k => finSum K (fun s =>
      K.mul (K.mul (comul i j k) (antipode j s)) (mul s k l)))) =
    K.mul (counit i) (unit l)
  antipode_right : ∀ i l,
    finSum K (fun j => finSum K (fun k => finSum K (fun s =>
      K.mul (K.mul (comul i j k) (antipode k s)) (mul j s l)))) =
    K.mul (counit i) (unit l)

/-- Commutativity of multiplication of a finite-dimensional Hopf algebra. -/
def IsCommutative {K : FieldData} (A : FdHopfAlgebra K) : Prop :=
  ∀ i j l, A.mul i j l = A.mul j i l

/-- An isomorphism of finite-dimensional Hopf algebras over `K`. -/
structure HopfIso {K : FieldData} (A B : FdHopfAlgebra K) where
  toMat : Fin A.dim → Fin B.dim → K.carrier
  invMat : Fin B.dim → Fin A.dim → K.carrier
  left_inv : ∀ i k,
    finSum K (fun j => K.mul (toMat i j) (invMat j k)) = kDelta K i k
  right_inv : ∀ i k,
    finSum K (fun j => K.mul (invMat i j) (toMat j k)) = kDelta K i k
  map_mul : ∀ i j l,
    finSum K (fun a => K.mul (A.mul i j a) (toMat a l)) =
    finSum K (fun p => finSum K (fun q =>
      K.mul (K.mul (toMat i p) (toMat j q)) (B.mul p q l)))
  map_unit : ∀ l,
    finSum K (fun i => K.mul (A.unit i) (toMat i l)) = B.unit l
  map_comul : ∀ i p q,
    finSum K (fun a => finSum K (fun b =>
      K.mul (A.comul i a b) (K.mul (toMat a p) (toMat b q)))) =
    finSum K (fun j => K.mul (toMat i j) (B.comul j p q))
  map_counit : ∀ i,
    finSum K (fun j => K.mul (toMat i j) (B.counit j)) = A.counit i

/-- A normalized convolution-invertible Hopf 2-cocycle on `A`. -/
structure HopfTwoCocycle {K : FieldData} (A : FdHopfAlgebra K) where
  sigma : Fin A.dim → Fin A.dim → K.carrier
  sigmaInv : Fin A.dim → Fin A.dim → K.carrier
  cocycle : ∀ i j k,
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      finSum K (fun a =>
        K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
          (K.mul (A.mul i2 j2 a) (K.mul (sigma i1 j1) (sigma a k)))))))) =
    finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
      finSum K (fun b =>
        K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2))
          (K.mul (A.mul j2 k2 b) (K.mul (sigma j1 k1) (sigma i b))))))))
  norm_left : ∀ j,
    finSum K (fun i => K.mul (A.unit i) (sigma i j)) = A.counit j
  norm_right : ∀ i,
    finSum K (fun j => K.mul (A.unit j) (sigma i j)) = A.counit i
  conv_left_inv : ∀ i j,
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
        (K.mul (sigmaInv i1 j1) (sigma i2 j2)))))) =
    K.mul (A.counit i) (A.counit j)
  conv_right_inv : ∀ i j,
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
        (K.mul (sigma i1 j1) (sigmaInv i2 j2)))))) =
    K.mul (A.counit i) (A.counit j)

/-- The Doi-Takeuchi 2-cocycle twisted multiplication structure constants `c * m_A * c^{-1}`. -/
def twistedMul {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j l : Fin A.dim) : K.carrier :=
  finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun i23 =>
    finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun j23 =>
      K.mul
        (K.mul (K.mul (A.comul i i1 i23) (A.comul i23 i2 i3))
          (K.mul (A.comul j j1 j23) (A.comul j23 j2 j3)))
        (K.mul (K.mul (c.sigma i1 j1) (A.mul i2 j2 l)) (c.sigmaInv i3 j3))))))))))

/-- `B` is a Doi-Takeuchi 2-cocycle deformation of `A` by `c`. -/
def IsCocycleDeformation {K : FieldData} (A : FdHopfAlgebra K)
    (c : HopfTwoCocycle A) (B : FdHopfAlgebra K) : Prop :=
  ∃ e : Fin A.dim ≃ Fin B.dim,
    (∀ i, B.unit (e i) = A.unit i) ∧
    (∀ i, B.counit (e i) = A.counit i) ∧
    (∀ i j k, B.comul (e i) (e j) (e k) = A.comul i j k) ∧
    (∀ i j l, B.mul (e i) (e j) (e l) = twistedMul A c i j l)

/-- A finite-dimensional right comodule over `A`. -/
structure RightComodule {K : FieldData} (A : FdHopfAlgebra K) where
  dim : Nat
  coact : Fin dim → Fin dim → Fin A.dim → K.carrier
  coassoc : ∀ a c i j,
    finSum K (fun b => K.mul (coact a b j) (coact b c i)) =
    finSum K (fun m => K.mul (coact a c m) (A.comul m i j))
  counit : ∀ a b,
    finSum K (fun i => K.mul (coact a b i) (A.counit i)) = kDelta K a b

/-- Matrix multiplication of two matrices over `K`. -/
def matMul (K : FieldData) {l m n : Nat}
    (f : Fin l → Fin m → K.carrier) (g : Fin m → Fin n → K.carrier) :
    Fin l → Fin n → K.carrier :=
  fun a c => finSum K (fun b => K.mul (f a b) (g b c))

/-- Kronecker product of two matrices over `K`. -/
def matTensor (K : FieldData) {m1 n1 m2 n2 : Nat}
    (f : Fin m1 → Fin n1 → K.carrier) (g : Fin m2 → Fin n2 → K.carrier) :
    Fin (m1 * m2) → Fin (n1 * n2) → K.carrier :=
  fun p q => K.mul (f (prodFst p) (prodFst q)) (g (prodSnd p) (prodSnd q))

/-- A morphism of right `A`-comodules. -/
structure ComoduleHom {K : FieldData} {A : FdHopfAlgebra K}
    (V W : RightComodule A) where
  mat : Fin V.dim → Fin W.dim → K.carrier
  colinear : ∀ a c i,
    finSum K (fun b => K.mul (V.coact a b i) (mat b c)) =
    finSum K (fun d => K.mul (mat a d) (W.coact d c i))

/-- The trivial 1-dimensional unit right `A`-comodule. -/
def unitComodule {K : FieldData} (A : FdHopfAlgebra K) : RightComodule A where
  dim := 1
  coact := fun _ _ i => A.unit i
  coassoc := fun _ _ i j => by
    have h1 : finSum K (fun (_ : Fin 1) => K.mul (A.unit j) (A.unit i)) =
        K.add K.zero (K.mul (A.unit j) (A.unit i)) := rfl
    rw [h1, K.zero_add, K.mul_comm]
    exact (A.comul_unit i j).symm
  counit := fun a b => by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp only [kDelta, ite_true]
    exact A.counit_unit

/-- The diagonal coaction of the tensor product of two right `A`-comodules. -/
def tensorCoact {K : FieldData} {A : FdHopfAlgebra K}
    (V W : RightComodule A) (p q : Fin (V.dim * W.dim)) (l : Fin A.dim) : K.carrier :=
  finSum K (fun i => finSum K (fun j =>
    K.mul (K.mul (V.coact (prodFst p) (prodFst q) i)
      (W.coact (prodSnd p) (prodSnd q) j)) (A.mul i j l)))

/-- Specification that `T` is the tensor product right comodule `V ⊗ W`. -/
def IsTensorOf {K : FieldData} {A : FdHopfAlgebra K}
    (V W T : RightComodule A) : Prop :=
  T.dim = V.dim * W.dim ∧
  ∀ (h : T.dim = V.dim * W.dim) p q l,
    T.coact (p.cast h.symm) (q.cast h.symm) l = tensorCoact V W p q l

/-- A monoidal equivalence between the categories of finite-dimensional right comodules
of `A` and `B`, including functoriality, natural equivalence, monoidal tensor
isomorphism, naturality, pentagon coherence, and left/right unitor triangle coherence. -/
structure MonoidalEquiv {K : FieldData} (A B : FdHopfAlgebra K) where
  F_obj : RightComodule A → RightComodule B
  F_map : ∀ {V W}, ComoduleHom V W → ComoduleHom (F_obj V) (F_obj W)
  G_obj : RightComodule B → RightComodule A
  G_map : ∀ {V W}, ComoduleHom V W → ComoduleHom (G_obj V) (G_obj W)
  F_preserves_id : ∀ (V : RightComodule A) (f : ComoduleHom V V),
    (∀ a b, f.mat a b = kDelta K a b) → ∀ a b, (F_map f).mat a b = kDelta K a b
  F_preserves_comp : ∀ {U V W : RightComodule A}
    (f : ComoduleHom U V) (g : ComoduleHom V W) (h : ComoduleHom U W),
    (∀ a c, h.mat a c = matMul K f.mat g.mat a c) →
    ∀ a c, (F_map h).mat a c = matMul K (F_map f).mat (F_map g).mat a c
  G_preserves_id : ∀ (V : RightComodule B) (f : ComoduleHom V V),
    (∀ a b, f.mat a b = kDelta K a b) → ∀ a b, (G_map f).mat a b = kDelta K a b
  G_preserves_comp : ∀ {U V W : RightComodule B}
    (f : ComoduleHom U V) (g : ComoduleHom V W) (h : ComoduleHom U W),
    (∀ a c, h.mat a c = matMul K f.mat g.mat a c) →
    ∀ a c, (G_map h).mat a c = matMul K (G_map f).mat (G_map g).mat a c
  eta : ∀ V : RightComodule A, ComoduleHom V (G_obj (F_obj V))
  etaInv : ∀ V : RightComodule A, ComoduleHom (G_obj (F_obj V)) V
  eta_left_inv : ∀ V a b, matMul K (eta V).mat (etaInv V).mat a b = kDelta K a b
  eta_right_inv : ∀ V a b, matMul K (etaInv V).mat (eta V).mat a b = kDelta K a b
  eta_nat : ∀ {V W : RightComodule A} (f : ComoduleHom V W) a b,
    matMul K f.mat (eta W).mat a b = matMul K (eta V).mat (G_map (F_map f)).mat a b
  eps : ∀ V : RightComodule B, ComoduleHom (F_obj (G_obj V)) V
  epsInv : ∀ V : RightComodule B, ComoduleHom V (F_obj (G_obj V))
  eps_left_inv : ∀ V a b, matMul K (eps V).mat (epsInv V).mat a b = kDelta K a b
  eps_right_inv : ∀ V a b, matMul K (epsInv V).mat (eps V).mat a b = kDelta K a b
  eps_nat : ∀ {V W : RightComodule B} (f : ComoduleHom V W) a b,
    matMul K (F_map (G_map f)).mat (eps W).mat a b = matMul K (eps V).mat f.mat a b
  phi : ∀ {V W TVW : RightComodule A} {BFVW : RightComodule B},
    IsTensorOf V W TVW → IsTensorOf (F_obj V) (F_obj W) BFVW →
    ComoduleHom BFVW (F_obj TVW)
  phiInv : ∀ {V W TVW : RightComodule A} {BFVW : RightComodule B},
    IsTensorOf V W TVW → IsTensorOf (F_obj V) (F_obj W) BFVW →
    ComoduleHom (F_obj TVW) BFVW
  phi_left_inv : ∀ {V W TVW : RightComodule A} {BFVW : RightComodule B}
    (hA : IsTensorOf V W TVW) (hB : IsTensorOf (F_obj V) (F_obj W) BFVW) a b,
    matMul K (phi hA hB).mat (phiInv hA hB).mat a b = kDelta K a b
  phi_right_inv : ∀ {V W TVW : RightComodule A} {BFVW : RightComodule B}
    (hA : IsTensorOf V W TVW) (hB : IsTensorOf (F_obj V) (F_obj W) BFVW) a b,
    matMul K (phiInv hA hB).mat (phi hA hB).mat a b = kDelta K a b
  phi_nat : ∀ {V1 W1 V2 W2 T1 T2 : RightComodule A} {B1 B2 : RightComodule B}
    (hA1 : IsTensorOf V1 W1 T1) (hB1 : IsTensorOf (F_obj V1) (F_obj W1) B1)
    (hA2 : IsTensorOf V2 W2 T2) (hB2 : IsTensorOf (F_obj V2) (F_obj W2) B2)
    (f : ComoduleHom V1 V2) (g : ComoduleHom W1 W2)
    (fgA : ComoduleHom T1 T2) (fgB : ComoduleHom B1 B2),
    (∀ p q, fgA.mat (p.cast hA1.1.symm) (q.cast hA2.1.symm) =
      matTensor K f.mat g.mat p q) →
    (∀ p q, fgB.mat (p.cast hB1.1.symm) (q.cast hB2.1.symm) =
      matTensor K (F_map f).mat (F_map g).mat p q) →
    ∀ a b, matMul K fgB.mat (phi hA2 hB2).mat a b =
      matMul K (phi hA1 hB1).mat (F_map fgA).mat a b
  phi_assoc : ∀ {U V W TUV TVW TL TR : RightComodule A}
    {BUV BVW BL BR BFUV_W FU_BVW : RightComodule B}
    (hUV : IsTensorOf U V TUV) (hBUV : IsTensorOf (F_obj U) (F_obj V) BUV)
    (hVW : IsTensorOf V W TVW) (hBVW : IsTensorOf (F_obj V) (F_obj W) BVW)
    (hL : IsTensorOf TUV W TL) (hBL : IsTensorOf BUV (F_obj W) BL)
    (hR : IsTensorOf U TVW TR) (hBR : IsTensorOf (F_obj U) BVW BR)
    (hBFUV_W : IsTensorOf (F_obj TUV) (F_obj W) BFUV_W)
    (hFU_BVW : IsTensorOf (F_obj U) (F_obj TVW) FU_BVW)
    (phiUV_id : ComoduleHom BL BFUV_W)
    (id_phiVW : ComoduleHom BR FU_BVW)
    (assocA : ComoduleHom TL TR) (assocB : ComoduleHom BL BR),
    (∀ p q, phiUV_id.mat (p.cast hBL.1.symm) (q.cast hBFUV_W.1.symm) =
      matTensor K (phi hUV hBUV).mat (kDelta K) p q) →
    (∀ p q, id_phiVW.mat (p.cast hBR.1.symm) (q.cast hFU_BVW.1.symm) =
      matTensor K (kDelta K) (phi hVW hBVW).mat p q) →
    (∀ a b, assocA.mat a b = natDelta K a.val b.val) →
    (∀ a b, assocB.mat a b = natDelta K a.val b.val) →
    ∀ a b,
      matMul K (matMul K phiUV_id.mat (phi hL hBFUV_W).mat) (F_map assocA).mat a b =
      matMul K (matMul K assocB.mat id_phiVW.mat) (phi hR hFU_BVW).mat a b
  phi0 : ComoduleHom (unitComodule B) (F_obj (unitComodule A))
  phi0Inv : ComoduleHom (F_obj (unitComodule A)) (unitComodule B)
  phi0_left_inv : ∀ a b, matMul K phi0.mat phi0Inv.mat a b = kDelta K a b
  phi0_right_inv : ∀ a b, matMul K phi0Inv.mat phi0.mat a b = kDelta K a b
  phi_left_unit : ∀ {V T1V : RightComodule A} {B1V BF1V : RightComodule B}
    (hA : IsTensorOf (unitComodule A) V T1V)
    (hB : IsTensorOf (unitComodule B) (F_obj V) B1V)
    (hBF : IsTensorOf (F_obj (unitComodule A)) (F_obj V) BF1V)
    (phi0_id : ComoduleHom B1V BF1V)
    (lA : ComoduleHom T1V V),
    (∀ p q, phi0_id.mat (p.cast hB.1.symm) (q.cast hBF.1.symm) =
      matTensor K phi0.mat (kDelta K) p q) →
    (∀ a b, lA.mat a b = natDelta K a.val b.val) →
    ∀ a b, matMul K (matMul K phi0_id.mat (phi hA hBF).mat) (F_map lA).mat a b =
      natDelta K a.val b.val
  phi_right_unit : ∀ {V TV1 : RightComodule A} {BV1 BFV1 : RightComodule B}
    (hA : IsTensorOf V (unitComodule A) TV1)
    (hB : IsTensorOf (F_obj V) (unitComodule B) BV1)
    (hBF : IsTensorOf (F_obj V) (F_obj (unitComodule A)) BFV1)
    (id_phi0 : ComoduleHom BV1 BFV1)
    (rA : ComoduleHom TV1 V),
    (∀ p q, id_phi0.mat (p.cast hB.1.symm) (q.cast hBF.1.symm) =
      matTensor K (kDelta K) phi0.mat p q) →
    (∀ a b, rA.mat a b = natDelta K a.val b.val) →
    ∀ a b, matMul K (matMul K id_phi0.mat (phi hA hBF).mat) (F_map rA).mat a b =
      natDelta K a.val b.val

theorem main :
    (∀ (K : FieldData) (A : FdHopfAlgebra K) (V W : RightComodule A),
      ∃ T : RightComodule A, IsTensorOf V W T) ∧
    (∀ (K : FieldData) (A : FdHopfAlgebra K) (c : HopfTwoCocycle A),
      ∃ B : FdHopfAlgebra K, IsCocycleDeformation A c B ∧ Nonempty (MonoidalEquiv A B)) ∧
    (∀ (K : FieldData) (A B : FdHopfAlgebra K),
      Nonempty (HopfIso A B) → IsCommutative A → IsCommutative B) ∧
    (∃ (K : FieldData) (A B : FdHopfAlgebra K),
      A.dim = 12 ∧ B.dim = 12 ∧
      Nonempty (MonoidalEquiv A B) ∧
      IsCommutative A ∧ ¬ IsCommutative B ∧
      ¬ Nonempty (HopfIso A B)) := by
  sorry

end OMA.S_mo_377228
