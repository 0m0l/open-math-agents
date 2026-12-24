import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_480928

/-!
# The Balmer Spectrum of a Tensor Triangulated Category:
# Universal Support Data, Reconstruction, Functoriality, and Picard Groups

This file formalizes Paul Balmer's (2005) theory of the spectrum `Spc(K)` of
prime thick tensor ideals of a tensor triangulated category `K`, together with
Galois correspondence / reconstruction of thick tensor ideals, contravariant
functoriality, and applications to the Picard group `Pic(K)`:

1. **Universal support datum (Balmer 2005, Theorem 3.2)**: the Zariski open
   vanishing family `U(a) = { P ∈ Spc(K) | a ∈ P }` (complement of
   `balmerSupp K a`) forms the universal support datum on `Spc(K)`: for every
   support datum `σ` on a type `X`, there exists a unique map
   `f : X → PrimeIdeal K` such that `σ.vanish a x ↔ (f x).ideal.mem a`.
2. **Galois correspondence, reconstruction, and contravariant functoriality**:
   `idealOfClosed K C` is a radical thick tensor ideal; `vanishOfIdeal` and
   `idealOfClosed` form a Galois connection; every thick tensor ideal equal to
   the intersection of primes containing it is reconstructed by
   `idealOfClosed K (vanishOfIdeal K I) = I`; and every tensor triangulated
   functor `F : K₁ → K₂` induces a spectrum map
   `Spc(F) : PrimeIdeal K₂ → PrimeIdeal K₁` preserving supports.
3. **Picard group and full Balmer support**: tensor-invertible objects
   `PicardElem K` form an abelian group under `tensor`, every invertible object
   has full Balmer support (`∀ P, balmerSupp K u.obj P`) and preserves supports
   under tensoring, and iterated suspension `n ↦ Σⁿ 1` defines a group
   homomorphism `ℤ → PicardElem K`.
4. **Concrete two-point spectrum reconstruction and Picard group computation**:
   there exists a tensor triangulated category `K` whose Balmer spectrum
   consists of exactly two distinct primes `P₀ ≠ P₁` and whose Picard group is
   isomorphic to `ℤ × ℤ`, illustrating how `Spc(K)` governs both reconstruction
   and `Pic(K)`.
-/

/-- Algebraic presentation of a skeletally small tensor triangulated category
at the level of isomorphism classes of objects, with suspension `shift`/`unshift`,
direct sum `biproduct`, symmetric monoidal `tensor`, and distinguished-triangle
relation `cone`. -/
structure TTCat where
  Obj : Type
  zero : Obj
  one : Obj
  shift : Obj → Obj
  unshift : Obj → Obj
  shift_unshift : ∀ a : Obj, shift (unshift a) = a
  unshift_shift : ∀ a : Obj, unshift (shift a) = a
  biproduct : Obj → Obj → Obj
  tensor : Obj → Obj → Obj
  tensor_assoc : ∀ a b c : Obj, tensor (tensor a b) c = tensor a (tensor b c)
  tensor_comm : ∀ a b : Obj, tensor a b = tensor b a
  tensor_one_left : ∀ a : Obj, tensor one a = a
  tensor_shift_left : ∀ a b : Obj, tensor (shift a) b = shift (tensor a b)
  cone : Obj → Obj → Obj → Prop

/-- A thick tensor ideal in a tensor triangulated category `K`. -/
structure ThickTensorIdeal (K : TTCat) where
  mem : K.Obj → Prop
  mem_zero : mem K.zero
  mem_shift : ∀ a : K.Obj, mem a → mem (K.shift a)
  mem_unshift : ∀ a : K.Obj, mem a → mem (K.unshift a)
  mem_cone : ∀ a b c : K.Obj, K.cone a b c → mem a → mem b → mem c
  mem_summand_left : ∀ a b : K.Obj, mem (K.biproduct a b) → mem a
  mem_summand_right : ∀ a b : K.Obj, mem (K.biproduct a b) → mem b
  mem_biproduct : ∀ a b : K.Obj, mem a → mem b → mem (K.biproduct a b)
  mem_tensor : ∀ a b : K.Obj, mem a → mem (K.tensor a b)

/-- A thick tensor ideal is radical if `a ⊗ a ∈ I` implies `a ∈ I`. -/
def IsRadical (K : TTCat) (I : ThickTensorIdeal K) : Prop :=
  ∀ a : K.Obj, I.mem (K.tensor a a) → I.mem a

/-- A point of the Balmer spectrum `Spc(K)`: a proper prime thick tensor ideal. -/
structure PrimeIdeal (K : TTCat) where
  ideal : ThickTensorIdeal K
  proper : ¬ ideal.mem K.one
  prime : ∀ a b : K.Obj, ideal.mem (K.tensor a b) → ideal.mem a ∨ ideal.mem b

/-- The Balmer support `supp(a) = { P ∈ Spc(K) | a ∉ P }`. -/
def balmerSupp (K : TTCat) (a : K.Obj) (P : PrimeIdeal K) : Prop :=
  ¬ P.ideal.mem a

/-- A Balmer support datum on a type `X` for `K`, formulated constructively via
the Zariski open vanishing loci `vanish a x` (meaning `x ∉ σ(a)`). -/
structure SupportData (K : TTCat) (X : Type) where
  vanish : K.Obj → X → Prop
  vanish_zero : ∀ x : X, vanish K.zero x
  vanish_one : ∀ x : X, ¬ vanish K.one x
  vanish_shift : ∀ (a : K.Obj) (x : X), vanish (K.shift a) x ↔ vanish a x
  vanish_biproduct : ∀ (a b : K.Obj) (x : X),
    vanish (K.biproduct a b) x ↔ vanish a x ∧ vanish b x
  vanish_tensor : ∀ (a b : K.Obj) (x : X),
    vanish (K.tensor a b) x ↔ vanish a x ∨ vanish b x
  vanish_cone : ∀ (a b c : K.Obj) (x : X),
    K.cone a b c → vanish a x → vanish b x → vanish c x

/-- The primes containing a thick tensor ideal `I` (complement of `supp(I)`). -/
def vanishOfIdeal (K : TTCat) (I : ThickTensorIdeal K) (P : PrimeIdeal K) : Prop :=
  ∀ a : K.Obj, I.mem a → P.ideal.mem a

/-- The thick tensor ideal of objects vanishing on every prime in `C`. -/
def idealOfClosed (K : TTCat) (C : PrimeIdeal K → Prop) : ThickTensorIdeal K where
  mem a := ∀ P : PrimeIdeal K, C P → P.ideal.mem a
  mem_zero := fun P _ => P.ideal.mem_zero
  mem_shift := fun a ha P hC => P.ideal.mem_shift a (ha P hC)
  mem_unshift := fun a ha P hC => P.ideal.mem_unshift a (ha P hC)
  mem_cone := fun a b c hcone ha hb P hC =>
    P.ideal.mem_cone a b c hcone (ha P hC) (hb P hC)
  mem_summand_left := fun a b hab P hC => P.ideal.mem_summand_left a b (hab P hC)
  mem_summand_right := fun a b hab P hC => P.ideal.mem_summand_right a b (hab P hC)
  mem_biproduct := fun a b ha hb P hC => P.ideal.mem_biproduct a b (ha P hC) (hb P hC)
  mem_tensor := fun a b ha P hC => P.ideal.mem_tensor a b (ha P hC)

/-- A strict tensor triangulated functor between tensor triangulated categories. -/
structure TTFunctor (K₁ K₂ : TTCat) where
  map : K₁.Obj → K₂.Obj
  map_zero : map K₁.zero = K₂.zero
  map_one : map K₁.one = K₂.one
  map_shift : ∀ a : K₁.Obj, map (K₁.shift a) = K₂.shift (map a)
  map_unshift : ∀ a : K₁.Obj, map (K₁.unshift a) = K₂.unshift (map a)
  map_biproduct : ∀ a b : K₁.Obj, map (K₁.biproduct a b) = K₂.biproduct (map a) (map b)
  map_tensor : ∀ a b : K₁.Obj, map (K₁.tensor a b) = K₂.tensor (map a) (map b)
  map_cone : ∀ a b c : K₁.Obj, K₁.cone a b c → K₂.cone (map a) (map b) (map c)

/-- A tensor-invertible object, i.e., an element of the Picard group `Pic(K)`. -/
structure PicardElem (K : TTCat) where
  obj : K.Obj
  inv : K.Obj
  mul_inv : K.tensor obj inv = K.one

/-- Multiplication in the Picard group `Pic(K)` induced by `K.tensor`. -/
def picMul (K : TTCat) (u v : PicardElem K) : PicardElem K where
  obj := K.tensor u.obj v.obj
  inv := K.tensor u.inv v.inv
  mul_inv := by
    rw [K.tensor_assoc, ← K.tensor_assoc v.obj, K.tensor_comm v.obj u.inv,
      K.tensor_assoc u.inv, ← K.tensor_assoc u.obj, u.mul_inv, K.tensor_one_left, v.mul_inv]

/-- Identity element `1` of `Pic(K)`. -/
def picOne (K : TTCat) : PicardElem K where
  obj := K.one
  inv := K.one
  mul_inv := K.tensor_one_left K.one

/-- Inverse element in `Pic(K)`. -/
def picInv (K : TTCat) (u : PicardElem K) : PicardElem K where
  obj := u.inv
  inv := u.obj
  mul_inv := by rw [K.tensor_comm, u.mul_inv]

/-- Iterated suspension/desuspension `Σⁿ a` for `n : ℤ`. -/
def shiftNat (K : TTCat) : Nat → K.Obj → K.Obj
  | 0, a => a
  | n + 1, a => K.shift (shiftNat K n a)

def unshiftNat (K : TTCat) : Nat → K.Obj → K.Obj
  | 0, a => a
  | n + 1, a => K.unshift (unshiftNat K n a)

def shiftInt (K : TTCat) : Int → K.Obj → K.Obj
  | Int.ofNat n, a => shiftNat K n a
  | Int.negSucc n, a => unshiftNat K (n + 1) a

theorem main :
    -- 1. Universal support datum on Spc(K) (Balmer 2005, Theorem 3.2):
    (∀ (K : TTCat),
      (∃ (S : SupportData K (PrimeIdeal K)),
        ∀ (a : K.Obj) (P : PrimeIdeal K), S.vanish a P ↔ P.ideal.mem a) ∧
      (∀ (X : Type) (σ : SupportData K X),
        ∃ (f : X → PrimeIdeal K),
          (∀ (a : K.Obj) (x : X), σ.vanish a x ↔ (f x).ideal.mem a) ∧
          (∀ (g : X → PrimeIdeal K),
            (∀ (a : K.Obj) (x : X), σ.vanish a x ↔ (g x).ideal.mem a) →
            g = f))) ∧
    -- 2. Galois correspondence, reconstruction of radical ideals, and functoriality:
    (∀ (K : TTCat),
      (∀ (C : PrimeIdeal K → Prop), IsRadical K (idealOfClosed K C)) ∧
      (∀ (I : ThickTensorIdeal K) (C : PrimeIdeal K → Prop),
        (∀ P : PrimeIdeal K, C P → vanishOfIdeal K I P) ↔
        (∀ a : K.Obj, I.mem a → (idealOfClosed K C).mem a)) ∧
      (∀ (I : ThickTensorIdeal K),
        (∀ a : K.Obj, (∀ P : PrimeIdeal K, vanishOfIdeal K I P → P.ideal.mem a) → I.mem a) →
        idealOfClosed K (vanishOfIdeal K I) = I)) ∧
    (∀ (K₁ K₂ : TTCat) (F : TTFunctor K₁ K₂),
      ∃ (spcF : PrimeIdeal K₂ → PrimeIdeal K₁),
        ∀ (a : K₁.Obj) (Q : PrimeIdeal K₂),
          balmerSupp K₁ a (spcF Q) ↔ balmerSupp K₂ (F.map a) Q) ∧
    -- 3. Picard group structure, full Balmer support, and suspension homomorphism ℤ → Pic(K):
    (∀ (K : TTCat),
      (∀ u v w : PicardElem K,
        (picMul K (picMul K u v) w).obj = (picMul K u (picMul K v w)).obj ∧
        (picMul K u v).obj = (picMul K v u).obj ∧
        (picMul K (picOne K) u).obj = u.obj ∧
        (picMul K u (picInv K u)).obj = (picOne K).obj) ∧
      (∀ (u : PicardElem K) (P : PrimeIdeal K), balmerSupp K u.obj P) ∧
      (∀ (u : PicardElem K) (a : K.Obj) (P : PrimeIdeal K),
        balmerSupp K (K.tensor u.obj a) P ↔ balmerSupp K a P) ∧
      (∃ (φ : Int → PicardElem K),
        (∀ n : Int, (φ n).obj = shiftInt K n K.one) ∧
        (∀ m n : Int, (φ (m + n)).obj = (picMul K (φ m) (φ n)).obj))) ∧
    -- 4. Concrete two-point spectrum reconstruction and Picard group Pic(K) ≅ ℤ × ℤ:
    (∃ (K : TTCat) (P₀ P₁ : PrimeIdeal K),
      P₀ ≠ P₁ ∧
      (∀ P : PrimeIdeal K, P = P₀ ∨ P = P₁) ∧
      (∃ (e : Int × Int → PicardElem K),
        (∀ p q : Int × Int,
          (e (p.1 + q.1, p.2 + q.2)).obj = (picMul K (e p) (e q)).obj) ∧
        (∀ p q : Int × Int, (e p).obj = (e q).obj → p = q) ∧
        (∀ u : PicardElem K, ∃ p : Int × Int, (e p).obj = u.obj))) := by
  sorry

end OMA.S_mo_480928
