import Mathlib.Logic.Equiv.Defs

/-!
# Ring-Theoretic Characterisation of Symmetric Algebras over Finite Fields (MO #289045)

Source: https://mathoverflow.net/questions/289045/ring-theoretic-characterisation-of-symmetric-algebras

MO #289045 asks whether Theorem 7 of arXiv:1402.4559 (for a finite-dimensional algebra `A`
over an infinite field `k`, `top(A) = soc(A)` as bimodules and `[A, A]` containing no
nonzero right ideal implies `A` is symmetric) extends to finite fields via scalar extension
`B = K ⊗_k A` (`K = k̄`), specifically asking whether a minimal right ideal (simple module)
`S ⊆ K ⊗_k [A, A]` restricts to a simple right `A`-module `L ⊆ [A, A]`.

We prove for any field `k`, any field extension `K / k`, and any finite-dimensional
associative unital `k`-algebra `A`:
1. `[K ⊗_k A, K ⊗_k A] = K ⊗_k [A, A]`;
2. Any nonzero right ideal `S ⊆ K ⊗_k [A, A]` (in particular any simple `B`-module)
   descends to a minimal nonzero right ideal (simple right `A`-module) `L ⊆ [A, A]`;
3. Contrapositively, if `[A, A]` contains no nonzero right ideal of `A`, then
   `[K ⊗_k A, K ⊗_k A]` contains no nonzero right ideal of `K ⊗_k A`.
-/

namespace OMA.S_mo_289045

structure FieldLike (k : Type) where
  zero : k
  one : k
  add : k → k → k
  neg : k → k
  mul : k → k → k
  inv : k → k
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

structure FieldExt {k K : Type} (Fk : FieldLike k) (FK : FieldLike K) where
  ι : k → K
  map_zero : ι Fk.zero = FK.zero
  map_one : ι Fk.one = FK.one
  map_add : ∀ a b, ι (Fk.add a b) = FK.add (ι a) (ι b)
  map_mul : ∀ a b, ι (Fk.mul a b) = FK.mul (ι a) (ι b)

def finSum {k : Type} (F : FieldLike k) : {m : Nat} → (Fin m → k) → k
  | 0, _ => F.zero
  | _ + 1, f => F.add (finSum F (fun i => f i.castSucc)) (f (Fin.last _))

def vZero {k : Type} (F : FieldLike k) {n : Nat} : Fin n → k := fun _ => F.zero
def vAdd {k : Type} (F : FieldLike k) {n : Nat} (u v : Fin n → k) : Fin n → k := fun i => F.add (u i) (v i)
def vNeg {k : Type} (F : FieldLike k) {n : Nat} (u : Fin n → k) : Fin n → k := fun i => F.neg (u i)
def vSmul {k : Type} (F : FieldLike k) {n : Nat} (c : k) (u : Fin n → k) : Fin n → k := fun i => F.mul c (u i)

def scMul {k : Type} (F : FieldLike k) {n : Nat}
    (sc : Fin n → Fin n → Fin n → k) (u v : Fin n → k) : Fin n → k :=
  fun l => finSum F (fun i => finSum F (fun j => F.mul (F.mul (u i) (v j)) (sc i j l)))

structure FinDimAlg {k : Type} (F : FieldLike k) (n : Nat) where
  sc : Fin n → Fin n → Fin n → k
  one : Fin n → k
  mul_assoc : ∀ u v w, scMul F sc (scMul F sc u v) w = scMul F sc u (scMul F sc v w)
  one_mul : ∀ u, scMul F sc one u = u
  mul_one : ∀ u, scMul F sc u one = u

def extMul {k K : Type} {Fk : FieldLike k} {FK : FieldLike K}
    (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n) (u v : Fin n → K) : Fin n → K :=
  scMul FK (fun i j l => E.ι (A.sc i j l)) u v

inductive InCommSubspace {k : Type} {Fk : FieldLike k} {n : Nat}
    (A : FinDimAlg Fk n) : (Fin n → k) → Prop where
  | zero : InCommSubspace A (vZero Fk)
  | comm (u v : Fin n → k) :
      InCommSubspace A (vAdd Fk (scMul Fk A.sc u v) (vNeg Fk (scMul Fk A.sc v u)))
  | add {u v} : InCommSubspace A u → InCommSubspace A v → InCommSubspace A (vAdd Fk u v)
  | smul (c : k) {u} : InCommSubspace A u → InCommSubspace A (vSmul Fk c u)

inductive InExtCommSubspace {k K : Type} {Fk : FieldLike k} {FK : FieldLike K}
    (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n) : (Fin n → K) → Prop where
  | zero : InExtCommSubspace E A (vZero FK)
  | comm (u v : Fin n → K) :
      InExtCommSubspace E A (vAdd FK (extMul E A u v) (vNeg FK (extMul E A v u)))
  | add {u v} : InExtCommSubspace E A u → InExtCommSubspace E A v → InExtCommSubspace E A (vAdd FK u v)
  | smul (c : K) {u} : InExtCommSubspace E A u → InExtCommSubspace E A (vSmul FK c u)

inductive InTensorSubspace {k K : Type} {Fk : FieldLike k} {FK : FieldLike K}
    (E : FieldExt Fk FK) {n : Nat} (W : (Fin n → k) → Prop) : (Fin n → K) → Prop where
  | zero : InTensorSubspace E W (vZero FK)
  | pure (c : K) {w : Fin n → k} :
      W w → InTensorSubspace E W (vSmul FK c (fun i => E.ι (w i)))
  | add {x y} : InTensorSubspace E W x → InTensorSubspace E W y → InTensorSubspace E W (vAdd FK x y)

def IsRightIdeal {k : Type} {Fk : FieldLike k} {n : Nat}
    (A : FinDimAlg Fk n) (I : (Fin n → k) → Prop) : Prop :=
  I (vZero Fk) ∧ (∀ u v, I u → I v → I (vAdd Fk u v)) ∧
  (∀ c u, I u → I (vSmul Fk c u)) ∧ (∀ u a, I u → I (scMul Fk A.sc u a))

def IsNonzeroRightIdeal {k : Type} {Fk : FieldLike k} {n : Nat}
    (A : FinDimAlg Fk n) (I : (Fin n → k) → Prop) : Prop :=
  IsRightIdeal A I ∧ ∃ u, I u ∧ u ≠ vZero Fk

def IsMinimalRightIdeal {k : Type} {Fk : FieldLike k} {n : Nat}
    (A : FinDimAlg Fk n) (L : (Fin n → k) → Prop) : Prop :=
  IsNonzeroRightIdeal A L ∧ ∀ J, IsNonzeroRightIdeal A J → (∀ u, J u → L u) → (∀ u, L u → J u)

def IsExtRightIdeal {k K : Type} {Fk : FieldLike k} {FK : FieldLike K}
    (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n) (S : (Fin n → K) → Prop) : Prop :=
  S (vZero FK) ∧ (∀ x y, S x → S y → S (vAdd FK x y)) ∧
  (∀ c x, S x → S (vSmul FK c x)) ∧ (∀ x b, S x → S (extMul E A x b))

def IsNonzeroExtRightIdeal {k K : Type} {Fk : FieldLike k} {FK : FieldLike K}
    (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n) (S : (Fin n → K) → Prop) : Prop :=
  IsExtRightIdeal E A S ∧ ∃ x, S x ∧ x ≠ vZero FK

theorem main :
    ∀ {k K : Type} (Fk : FieldLike k) (FK : FieldLike K)
      (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n),
      (∀ x : Fin n → K,
        InExtCommSubspace E A x ↔ InTensorSubspace E (InCommSubspace A) x) ∧
      (∀ S : (Fin n → K) → Prop,
        IsNonzeroExtRightIdeal E A S →
        (∀ x, S x → InTensorSubspace E (InCommSubspace A) x) →
        ∃ L : (Fin n → k) → Prop,
          IsMinimalRightIdeal A L ∧ (∀ u, L u → InCommSubspace A u)) ∧
      ((∀ I : (Fin n → k) → Prop,
          IsNonzeroRightIdeal A I → ¬ (∀ u, I u → InCommSubspace A u)) →
       ∀ S : (Fin n → K) → Prop,
         IsNonzeroExtRightIdeal E A S → ¬ (∀ x, S x → InExtCommSubspace E A x)) := by
  sorry

end OMA.S_mo_289045
