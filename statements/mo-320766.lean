import Mathlib.Init

/-!
# Artin's Linear Independence of Characters and Tannakian / Galois Descent (mo-320766)

This file formalizes the relationship between Artin's linear independence of
characters, Grothendieck's Galois equivalence for finite étale algebras, and
the Tannakian linearization functor `X ↦ Map(X, K)`:

1. **Artin's Linear Independence of Characters**:
   - For any field `K` and any monoid `M`, pairwise distinct monoid characters
     `χ_1, ..., χ_r : M → Kˣ` are `K`-linearly independent in `M → K`.
   - As a direct corollary, for any commutative `k`-algebra `A` and any field
     extension `K/k`, pairwise distinct `k`-algebra homomorphisms
     `ι_1, ..., ι_r : A → K` are `K`-linearly independent in `A → K`.
2. **Tannakian Comparison Isomorphism and Galois Reconstruction**:
   For any finite Galois extension `K/k` with finite Galois group `G` and any
   `K`-split finite étale `k`-algebra `A`:
   - The set `Π(A) = Hom_{k-Alg}(A, K)` has exact cardinality `deg A` and
     carries the canonical `G`-action `(σ · ι)(a) = σ(ι(a))`.
   - The canonical evaluation morphism
     `Φ_A : A ⊗_k K → Map(Π(A), K)`, `a ⊗ λ ↦ (ι ↦ λ · ι(a))`
     is a `G`-equivariant `K`-algebra isomorphism, natural in `A`.
   - Taking `G`-invariants yields a natural `k`-algebra isomorphism
     `η_A : A → Map_G(Π(A), K)`, `a ↦ (ι ↦ ι(a))`.
3. **Galois / Tannakian Descent for Finite `G`-Sets**:
   For every finite `G`-set `X`:
   - The descent comparison map `Ψ_X : Map_G(X, K) ⊗_k K → Map(X, K)` is a
     `G`-equivariant `K`-algebra isomorphism (so `Map_G(X, K)` is a `K`-split
     finite étale `k`-algebra of degree `|X|`).
   - Evaluation `x ↦ (f ↦ f(x))` is a `G`-equivariant bijection
     `X ≃ Hom_{k-Alg}(Map_G(X, K), K)`.
4. **Concrete Non-Degenerate Instantiation**:
   Explicit realization over `k = ℚ`, `K = ℚ(√2)`, `G = ℤ/2ℤ`, and
   `A = ℚ(√2)` of degree `2`.
-/

namespace OMA.S_mo_320766

/-! ## Section 1: Fields, Monoids, Finite Groups, and Finite Sums -/

/-- A commutative field with decidable equality. -/
structure FieldStruct where
  Carrier : Type
  decEq : DecidableEq Carrier
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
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
  inv_zero : inv zero = zero

/-- Finite sum over `Fin n` in a field `K`. -/
def fieldFinSum (K : FieldStruct) : {n : Nat} → (Fin n → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (fieldFinSum K (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-- A monoid structure on a carrier type. -/
structure MonoidStruct where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- A character of a monoid `M` into the multiplicative group `Kˣ` of a field `K`. -/
structure MonoidChar (M : MonoidStruct) (K : FieldStruct) where
  toFun : M.Carrier → K.Carrier
  map_one : toFun M.one = K.one
  map_mul : ∀ x y, toFun (M.mul x y) = K.mul (toFun x) (toFun y)
  ne_zero : ∀ x, toFun x ≠ K.zero

/-- A finite group carried by `Fin order`. -/
structure FinGroup where
  order : Nat
  pos : 0 < order
  one : Fin order
  mul : Fin order → Fin order → Fin order
  inv : Fin order → Fin order
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-! ## Section 2: Commutative `k`-Algebras and Base Change `A ⊗_k K` -/

/-- A commutative associative unital `k`-algebra over a field `k`. -/
structure KAlg (k : FieldStruct) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  smul_one : ∀ a, smul k.one a = a
  smul_mul_assoc : ∀ r s a, smul (k.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (k.add r s) a = add (smul r a) (smul s a)
  smul_mul_left : ∀ r a b, mul (smul r a) b = smul r (mul a b)

/-- A `k`-algebra homomorphism. -/
structure KAlgHom {k : FieldStruct} (A B : KAlg k) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (A.smul r a) = B.smul r (toFun a)

/-- Composition of `k`-algebra homomorphisms. -/
def KAlgHom.comp {k : FieldStruct} {A B C : KAlg k}
    (g : KAlgHom B C) (f : KAlgHom A B) : KAlgHom A C where
  toFun a := g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add a b := by rw [f.map_add, g.map_add]
  map_mul a b := by rw [f.map_mul, g.map_mul]
  map_smul r a := by rw [f.map_smul, g.map_smul]

/-- An isomorphism of `k`-algebras. -/
structure KAlgIso {k : FieldStruct} (A B : KAlg k) where
  hom : KAlgHom A B
  inv : KAlgHom B A
  hom_inv : ∀ b, hom.toFun (inv.toFun b) = b
  inv_hom : ∀ a, inv.toFun (hom.toFun a) = a

/-- The product `K`-algebra `K^n = (Fin n → K)`. -/
def ProdKAlg (K : FieldStruct) (n : Nat) : KAlg K where
  Carrier := Fin n → K.Carrier
  zero _ := K.zero
  one _ := K.one
  add f g i := K.add (f i) (g i)
  neg f i := K.neg (f i)
  mul f g i := K.mul (f i) (g i)
  smul c f i := K.mul c (f i)
  add_assoc f g h := funext fun i => K.add_assoc (f i) (g i) (h i)
  add_comm f g := funext fun i => K.add_comm (f i) (g i)
  zero_add f := funext fun i => K.zero_add (f i)
  add_left_neg f := funext fun i => K.add_left_neg (f i)
  mul_assoc f g h := funext fun i => K.mul_assoc (f i) (g i) (h i)
  mul_comm f g := funext fun i => K.mul_comm (f i) (g i)
  one_mul f := funext fun i => K.one_mul (f i)
  left_distrib f g h := funext fun i => K.left_distrib (f i) (g i) (h i)
  smul_one f := funext fun i => K.one_mul (f i)
  smul_mul_assoc r s f := funext fun i => K.mul_assoc r s (f i)
  smul_add r f g := funext fun i => K.left_distrib r (f i) (g i)
  add_smul r s f := funext fun i => by
    rw [K.mul_comm, K.left_distrib, K.mul_comm (f i) r, K.mul_comm (f i) s]
  smul_mul_left r f g := funext fun i => K.mul_assoc r (f i) (g i)

/-- A field extension `K/k` given by a field `K` and a field embedding `embed : k → K`. -/
structure FieldExt (k : FieldStruct) where
  K : FieldStruct
  embed : k.Carrier → K.Carrier
  embed_zero : embed k.zero = K.zero
  embed_one : embed k.one = K.one
  embed_add : ∀ r s, embed (k.add r s) = K.add (embed r) (embed s)
  embed_mul : ∀ r s, embed (k.mul r s) = K.mul (embed r) (embed s)

/-- The `k`-algebra structure on the top field `K` of a field extension `E : FieldExt k`. -/
abbrev FieldExt.toKAlg {k : FieldStruct} (E : FieldExt k) : KAlg k where
  Carrier := E.K.Carrier
  zero := E.K.zero
  one := E.K.one
  add := E.K.add
  neg := E.K.neg
  mul := E.K.mul
  smul r x := E.K.mul (E.embed r) x
  add_assoc := E.K.add_assoc
  add_comm := E.K.add_comm
  zero_add := E.K.zero_add
  add_left_neg := E.K.add_left_neg
  mul_assoc := E.K.mul_assoc
  mul_comm := E.K.mul_comm
  one_mul := E.K.one_mul
  left_distrib := E.K.left_distrib
  smul_one a := by rw [E.embed_one, E.K.one_mul]
  smul_mul_assoc r s a := by rw [E.embed_mul, E.K.mul_assoc]
  smul_add r a b := E.K.left_distrib (E.embed r) a b
  add_smul r s a := by
    rw [E.embed_add, E.K.mul_comm, E.K.left_distrib,
        E.K.mul_comm a (E.embed r), E.K.mul_comm a (E.embed s)]
  smul_mul_left r a b := E.K.mul_assoc (E.embed r) a b

/-- Generating relations for the tensor product `A ⊗_k K` represented as formal
finite sums `List (A.Carrier × E.K.Carrier)` of pure tensors `a ⊗ λ`. -/
inductive TensorRel {k : FieldStruct} (A : KAlg k) (E : FieldExt k) :
    List (A.Carrier × E.K.Carrier) → List (A.Carrier × E.K.Carrier) → Prop
  | refl (l) : TensorRel A E l l
  | symm {l1 l2} : TensorRel A E l1 l2 → TensorRel A E l2 l1
  | trans {l1 l2 l3} : TensorRel A E l1 l2 → TensorRel A E l2 l3 → TensorRel A E l1 l3
  | append_congr {l1 l2 r1 r2} :
      TensorRel A E l1 l2 → TensorRel A E r1 r2 → TensorRel A E (l1 ++ r1) (l2 ++ r2)
  | append_comm (l1 l2) : TensorRel A E (l1 ++ l2) (l2 ++ l1)
  | add_left (a1 a2 c) : TensorRel A E [(A.add a1 a2, c)] [(a1, c), (a2, c)]
  | add_right (a c1 c2) : TensorRel A E [(a, E.K.add c1 c2)] [(a, c1), (a, c2)]
  | zero_left (c) : TensorRel A E [(A.zero, c)] []
  | zero_right (a) : TensorRel A E [(a, E.K.zero)] []
  | smul_mid (r a c) : TensorRel A E [(A.smul r a, c)] [(a, E.K.mul (E.embed r) c)]

/-- Carrier of the base change `A ⊗_k K`. -/
def BaseChangeCarrier {k : FieldStruct} (A : KAlg k) (E : FieldExt k) : Type :=
  Quot (TensorRel A E)

/-- Pure tensor `a ⊗ c` in `A ⊗_k K`. -/
def pureTensor {k : FieldStruct} {A : KAlg k} {E : FieldExt k}
    (a : A.Carrier) (c : E.K.Carrier) : BaseChangeCarrier A E :=
  Quot.mk (TensorRel A E) [(a, c)]

/-- Multiplication on raw tensor lists. -/
def rawTensorMul {k : FieldStruct} (A : KAlg k) (E : FieldExt k) :
    List (A.Carrier × E.K.Carrier) → List (A.Carrier × E.K.Carrier) →
    List (A.Carrier × E.K.Carrier)
  | [], _ => []
  | (a, c) :: rest, l2 =>
      l2.map (fun p => (A.mul a p.1, E.K.mul c p.2)) ++ rawTensorMul A E rest l2

/-- Scalar multiplication by `K` on raw tensor lists. -/
def rawTensorSmul {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (c : E.K.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    List (A.Carrier × E.K.Carrier) :=
  l.map (fun p => (p.1, E.K.mul c p.2))

/-- Negation on raw tensor lists. -/
def rawTensorNeg {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (l : List (A.Carrier × E.K.Carrier)) : List (A.Carrier × E.K.Carrier) :=
  l.map (fun p => (p.1, E.K.neg p.2))

/-- Evaluation of a raw tensor list under a `k`-algebra map `A → B` and a
`K`-linear target `B` (specifically, for a `K`-algebra `B` with a `k`-algebra
map `f : A → B` and `g : K → B`, here specialized to `B = (X → K)`). -/
def rawEvalAt {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (ι : KAlgHom A E.toKAlg) : List (A.Carrier × E.K.Carrier) → E.K.Carrier
  | [] => E.K.zero
  | (a, c) :: rest => E.K.add (E.K.mul c (ι.toFun a)) (rawEvalAt A E ι rest)

/-- Well-definedness of `rawEvalAt` on `TensorRel`. -/
def evalAtTensor {k : FieldStruct} (A : KAlg k) (E : FieldExt k)
    (ι : KAlgHom A E.toKAlg) : BaseChangeCarrier A E → E.K.Carrier :=
  Quot.lift (rawEvalAt A E ι) (by
    intro l1 l2 h
    have happ : ∀ u v, rawEvalAt A E ι (u ++ v) =
        E.K.add (rawEvalAt A E ι u) (rawEvalAt A E ι v) := by
      intro u v
      induction u with
      | nil => exact (E.K.zero_add _).symm
      | cons p rest ih =>
        change E.K.add (E.K.mul p.2 (ι.toFun p.1)) (rawEvalAt A E ι (rest ++ v)) =
               E.K.add (E.K.add (E.K.mul p.2 (ι.toFun p.1)) (rawEvalAt A E ι rest)) (rawEvalAt A E ι v)
        rw [ih, E.K.add_assoc]
    have hmul0 : ∀ x, E.K.mul x E.K.zero = E.K.zero := fun x => by
      have h1 : E.K.add (E.K.mul x E.K.zero) (E.K.mul x E.K.zero) = E.K.mul x E.K.zero := by
        rw [← E.K.left_distrib, E.K.zero_add]
      have h2 := congrArg (E.K.add (E.K.neg (E.K.mul x E.K.zero))) h1
      rw [← E.K.add_assoc, E.K.add_left_neg, E.K.zero_add] at h2
      exact h2
    have h0mul : ∀ x, E.K.mul E.K.zero x = E.K.zero := fun x => by
      rw [E.K.mul_comm]; exact hmul0 x
    have hadd0 : ∀ x, E.K.add x E.K.zero = x := fun x => by
      rw [E.K.add_comm, E.K.zero_add]
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | append_congr _ _ ih1 ih2 => rw [happ, happ, ih1, ih2]
    | append_comm u v => rw [happ, happ, E.K.add_comm]
    | add_left a1 a2 c =>
      change E.K.add (E.K.mul c (ι.toFun (A.add a1 a2))) E.K.zero =
             E.K.add (E.K.mul c (ι.toFun a1)) (E.K.add (E.K.mul c (ι.toFun a2)) E.K.zero)
      rw [ι.map_add, E.K.left_distrib, hadd0, hadd0]
    | add_right a c1 c2 =>
      change E.K.add (E.K.mul (E.K.add c1 c2) (ι.toFun a)) E.K.zero =
             E.K.add (E.K.mul c1 (ι.toFun a)) (E.K.add (E.K.mul c2 (ι.toFun a)) E.K.zero)
      rw [hadd0, hadd0, E.K.mul_comm, E.K.left_distrib,
          E.K.mul_comm (ι.toFun a) c1, E.K.mul_comm (ι.toFun a) c2]
    | zero_left c =>
      change E.K.add (E.K.mul c (ι.toFun A.zero)) E.K.zero = E.K.zero
      rw [ι.map_zero, hmul0, E.K.zero_add]
    | zero_right a =>
      change E.K.add (E.K.mul E.K.zero (ι.toFun a)) E.K.zero = E.K.zero
      rw [h0mul, E.K.zero_add]
    | smul_mid r a c =>
      change E.K.add (E.K.mul c (ι.toFun (A.smul r a))) E.K.zero =
             E.K.add (E.K.mul (E.K.mul (E.embed r) c) (ι.toFun a)) E.K.zero
      rw [hadd0, hadd0, ι.map_smul]
      change E.K.mul c (E.K.mul (E.embed r) (ι.toFun a)) =
             E.K.mul (E.K.mul (E.embed r) c) (ι.toFun a)
      rw [← E.K.mul_assoc, E.K.mul_comm c (E.embed r)])

/-- A `K`-algebra structure `BaseChangeAlg A E` on `A ⊗_k K` whose operations
agree with `++`, `rawTensorNeg`, `rawTensorMul`, `rawTensorSmul` on representatives. -/
structure BaseChangeAlg {k : FieldStruct} (A : KAlg k) (E : FieldExt k) where
  alg : KAlg E.K
  carrier_eq : alg.Carrier = BaseChangeCarrier A E
  zero_eq : alg.zero = carrier_eq ▸ Quot.mk (TensorRel A E) []
  one_eq : alg.one = carrier_eq ▸ pureTensor A.one E.K.one
  add_eq : ∀ l1 l2,
    alg.add (carrier_eq ▸ Quot.mk (TensorRel A E) l1) (carrier_eq ▸ Quot.mk (TensorRel A E) l2) =
    carrier_eq ▸ Quot.mk (TensorRel A E) (l1 ++ l2)
  neg_eq : ∀ l,
    alg.neg (carrier_eq ▸ Quot.mk (TensorRel A E) l) =
    carrier_eq ▸ Quot.mk (TensorRel A E) (rawTensorNeg A E l)
  mul_eq : ∀ l1 l2,
    alg.mul (carrier_eq ▸ Quot.mk (TensorRel A E) l1) (carrier_eq ▸ Quot.mk (TensorRel A E) l2) =
    carrier_eq ▸ Quot.mk (TensorRel A E) (rawTensorMul A E l1 l2)
  smul_eq : ∀ c l,
    alg.smul c (carrier_eq ▸ Quot.mk (TensorRel A E) l) =
    carrier_eq ▸ Quot.mk (TensorRel A E) (rawTensorSmul A E c l)

/-! ## Section 3: Finite Galois Extensions, Finite `G`-Sets, and Split Étale Algebras -/

/-- A finite Galois extension `K/k` with finite Galois group `G` acting by
`k`-algebra automorphisms on `K`, fixed field `K^G = k`, and surjectivity of
the canonical Galois map `K ⊗_k K → Map(G, K)`. -/
structure GaloisExt (k : FieldStruct) extends FieldExt k where
  G : FinGroup
  act : Fin G.order → K.Carrier → K.Carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ σ τ x, act (G.mul σ τ) x = act σ (act τ x)
  act_zero : ∀ σ, act σ K.zero = K.zero
  act_one_val : ∀ σ, act σ K.one = K.one
  act_add : ∀ σ x y, act σ (K.add x y) = K.add (act σ x) (act σ y)
  act_mul_val : ∀ σ x y, act σ (K.mul x y) = K.mul (act σ x) (act σ y)
  act_embed : ∀ σ r, act σ (embed r) = embed r
  fixed_field : ∀ x, (∀ σ, act σ x = x) → ∃ r : k.Carrier, embed r = x
  galois_split : ∀ φ : Fin G.order → K.Carrier,
    ∃ z : BaseChangeCarrier toFieldExt.toKAlg toFieldExt,
      ∀ σ : Fin G.order,
        evalAtTensor toFieldExt.toKAlg toFieldExt
          { toFun := act σ
            map_zero := act_zero σ
            map_one := act_one_val σ
            map_add := act_add σ
            map_mul := act_mul_val σ
            map_smul := fun r a => by rw [act_mul_val, act_embed] } z = φ σ

/-- The `k`-algebra automorphism of `K` associated to `σ ∈ G`. -/
def GaloisExt.actHom {k : FieldStruct} (E : GaloisExt k) (σ : Fin E.G.order) :
    KAlgHom E.toKAlg E.toKAlg where
  toFun := E.act σ
  map_zero := E.act_zero σ
  map_one := E.act_one_val σ
  map_add := E.act_add σ
  map_mul := E.act_mul_val σ
  map_smul r a := by rw [E.act_mul_val, E.act_embed]

/-- A finite `G`-set carried by `Fin size`. -/
structure FinGSet (G : FinGroup) where
  size : Nat
  act : Fin G.order → Fin size → Fin size
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ σ τ x, act (G.mul σ τ) x = act σ (act τ x)

/-- Bijectivity of a function (injective and surjective). -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- The `k`-algebra `Map_G(X, K)` of `G`-equivariant maps from a `G`-set
`(X, act)` to `K`. -/
def MapGAlg {k : FieldStruct} (E : GaloisExt k)
    (X : Type) (act : Fin E.G.order → X → X) : KAlg k where
  Carrier := { f : X → E.K.Carrier // ∀ σ x, f (act σ x) = E.act σ (f x) }
  zero := ⟨fun _ => E.K.zero, fun σ _ => (E.act_zero σ).symm⟩
  one := ⟨fun _ => E.K.one, fun σ _ => (E.act_one_val σ).symm⟩
  add f g := ⟨fun x => E.K.add (f.val x) (g.val x),
    fun σ x => by dsimp only; rw [f.property, g.property, E.act_add]⟩
  neg f := ⟨fun x => E.K.neg (f.val x), fun σ x => by
    dsimp only
    have h1 : E.K.add (E.act σ (E.K.neg (f.val x))) (E.act σ (f.val x)) = E.K.zero := by
      rw [← E.act_add, E.K.add_left_neg, E.act_zero]
    have h2 := congrArg (E.K.add (E.K.neg (E.act σ (f.val x)))) h1
    rw [E.K.add_comm (E.K.neg (E.act σ (f.val x))), E.K.add_assoc,
        E.K.add_comm (E.act σ (f.val x)), E.K.add_left_neg,
        E.K.add_comm (E.act σ (E.K.neg (f.val x))), E.K.zero_add,
        E.K.add_comm (E.K.neg (E.act σ (f.val x))), E.K.zero_add] at h2
    rw [f.property, ← h2]⟩
  mul f g := ⟨fun x => E.K.mul (f.val x) (g.val x),
    fun σ x => by dsimp only; rw [f.property, g.property, E.act_mul_val]⟩
  smul r f := ⟨fun x => E.K.mul (E.embed r) (f.val x),
    fun σ x => by dsimp only; rw [f.property, E.act_mul_val, E.act_embed]⟩
  add_assoc f g h := Subtype.ext (funext fun x => E.K.add_assoc (f.val x) (g.val x) (h.val x))
  add_comm f g := Subtype.ext (funext fun x => E.K.add_comm (f.val x) (g.val x))
  zero_add f := Subtype.ext (funext fun x => E.K.zero_add (f.val x))
  add_left_neg f := Subtype.ext (funext fun x => E.K.add_left_neg (f.val x))
  mul_assoc f g h := Subtype.ext (funext fun x => E.K.mul_assoc (f.val x) (g.val x) (h.val x))
  mul_comm f g := Subtype.ext (funext fun x => E.K.mul_comm (f.val x) (g.val x))
  one_mul f := Subtype.ext (funext fun x => E.K.one_mul (f.val x))
  left_distrib f g h := Subtype.ext (funext fun x => E.K.left_distrib (f.val x) (g.val x) (h.val x))
  smul_one f := Subtype.ext (funext fun x => by dsimp only; rw [E.embed_one, E.K.one_mul])
  smul_mul_assoc r s f := Subtype.ext (funext fun x => by dsimp only; rw [E.embed_mul, E.K.mul_assoc])
  smul_add r f g := Subtype.ext (funext fun x => E.K.left_distrib (E.embed r) (f.val x) (g.val x))
  add_smul r s f := Subtype.ext (funext fun x => by
    dsimp only
    rw [E.embed_add, E.K.mul_comm, E.K.left_distrib,
        E.K.mul_comm (f.val x) (E.embed r), E.K.mul_comm (f.val x) (E.embed s)])
  smul_mul_left r f g := Subtype.ext (funext fun x => E.K.mul_assoc (E.embed r) (f.val x) (g.val x))

/-- Grothendieck's `G`-action on `Π(A) = Hom_{k-Alg}(A, K)`: `(σ · ι)(a) = σ(ι(a))`. -/
def piAction {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (σ : Fin E.G.order) (ι : KAlgHom A E.toKAlg) : KAlgHom A E.toKAlg :=
  KAlgHom.comp (E.actHom σ) ι

/-- Semilinear `G`-action on `Map(X, K)`: `(σ · φ)(x) = σ(φ(σ⁻¹ · x))`. -/
def semilinAction {k : FieldStruct} (E : GaloisExt k)
    (X : Type) (act : Fin E.G.order → X → X)
    (σ : Fin E.G.order) (φ : X → E.K.Carrier) : X → E.K.Carrier :=
  fun x => E.act σ (φ (act (E.G.inv σ) x))

/-- Right-factor `G`-action on raw tensor lists: `a ⊗ λ ↦ a ⊗ σ(λ)`. -/
def rawTensorAct {k : FieldStruct} (A : KAlg k) (E : GaloisExt k)
    (σ : Fin E.G.order) (l : List (A.Carrier × E.K.Carrier)) :
    List (A.Carrier × E.K.Carrier) :=
  l.map (fun p => (p.1, E.act σ p.2))

/-- The canonical evaluation map `Φ_A : A ⊗_k K → Map(Π(A), K)` sending
`a ⊗ λ` to `ι ↦ λ · ι(a)`. -/
def evalComparison {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (z : BaseChangeCarrier A E.toFieldExt) : KAlgHom A E.toKAlg → E.K.Carrier :=
  fun ι => evalAtTensor A E.toFieldExt ι z

/-- The canonical reconstruction map `η_A : A → Map_G(Π(A), K)` sending
`a` to `ι ↦ ι(a)`. -/
def reconMap {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) :
    KAlgHom A (MapGAlg E (KAlgHom A E.toKAlg) (piAction E A)) where
  toFun a := ⟨fun ι => ι.toFun a, fun _ _ => rfl⟩
  map_zero := Subtype.ext (funext fun ι => ι.map_zero)
  map_one := Subtype.ext (funext fun ι => ι.map_one)
  map_add a b := Subtype.ext (funext fun ι => ι.map_add a b)
  map_mul a b := Subtype.ext (funext fun ι => ι.map_mul a b)
  map_smul r a := Subtype.ext (funext fun ι => ι.map_smul r a)

/-- The canonical Galois descent map `Ψ_X : Map_G(X, K) ⊗_k K → Map(X, K)`
sending `f ⊗ λ` to `x ↦ λ · f(x)`. -/
def descentComparison {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (z : BaseChangeCarrier (MapGAlg E (Fin X.size) X.act) E.toFieldExt) :
    Fin X.size → E.K.Carrier :=
  fun x => evalAtTensor (MapGAlg E (Fin X.size) X.act) E.toFieldExt
    { toFun := fun f => f.val x
      map_zero := rfl
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl
      map_smul := fun _ _ => rfl } z

/-- A `K`-split finite étale `k`-algebra of degree `deg`: a commutative
`k`-algebra `alg` equipped with a `K`-algebra isomorphism `alg ⊗_k K ≅ K^{deg}`. -/
structure SplitEtaleAlg {k : FieldStruct} (E : GaloisExt k) where
  alg : KAlg k
  deg : Nat
  bc : BaseChangeAlg alg E.toFieldExt
  splitIso : KAlgIso bc.alg (ProdKAlg E.K deg)

/-- **Main Theorem (Artin's Linear Independence & Tannakian / Galois Descent)**:
1. **Artin's Linear Independence**:
   - Pairwise distinct monoid characters `M → Kˣ` are `K`-linearly independent.
   - Pairwise distinct `k`-algebra homomorphisms `A → K` are `K`-linearly
     independent.
2. **Tannakian Comparison & Reconstruction for Split Étale Algebras**:
   For every finite Galois extension `E : GaloisExt k` and every `K`-split
   finite étale `k`-algebra `A : SplitEtaleAlg E`:
   - `Π(A) = Hom_{k-Alg}(A, K)` is in bijection with `Fin A.deg`.
   - `Φ_A : A ⊗_k K → Map(Π(A), K)` is a bijection (hence a `K`-algebra
     isomorphism on `A.bc.alg`) that is `G`-equivariant and natural in `A`.
   - `η_A : A → Map_G(Π(A), K)` is a `k`-algebra isomorphism (bijective).
3. **Galois / Tannakian Descent for Finite `G`-Sets**:
   For every finite Galois extension `E : GaloisExt k` and every finite `G`-set
   `X : FinGSet E.G`:
   - `Ψ_X : Map_G(X, K) ⊗_k K → Map(X, K)` is a bijection (and `Map_G(X, K)`
     admits a `SplitEtaleAlg E` structure of degree `X.size`).
   - Evaluation `x ↦ (f ↦ f(x))` is a `G`-equivariant bijection
     `Fin X.size ≃ Hom_{k-Alg}(Map_G(X, K), K)`.
4. **Concrete Non-Degenerate Instantiation**:
   There exist a field `k`, a finite Galois extension `E : GaloisExt k` with
   `E.G.order = 2`, and a `K`-split finite étale `k`-algebra `A : SplitEtaleAlg E`
   of degree `2` admitting two distinct `k`-algebra homomorphisms `A → E.K`. -/
theorem main :
    -- Part 1a: Artin's linear independence of monoid characters
    (∀ (M : MonoidStruct) (K : FieldStruct) (r : Nat)
       (χ : Fin r → MonoidChar M K),
       (∀ i j : Fin r, i ≠ j → ∃ m : M.Carrier, (χ i).toFun m ≠ (χ j).toFun m) →
       ∀ c : Fin r → K.Carrier,
         (∀ m : M.Carrier, fieldFinSum K (fun i => K.mul (c i) ((χ i).toFun m)) = K.zero) →
         ∀ i : Fin r, c i = K.zero) ∧
    -- Part 1b: Linear independence of k-algebra homomorphisms A → K
    (∀ (k : FieldStruct) (E : FieldExt k) (A : KAlg k) (r : Nat)
       (ι : Fin r → KAlgHom A E.toKAlg),
       (∀ i j : Fin r, i ≠ j → ∃ a : A.Carrier, (ι i).toFun a ≠ (ι j).toFun a) →
       ∀ c : Fin r → E.K.Carrier,
         (∀ a : A.Carrier, fieldFinSum E.K (fun i => E.K.mul (c i) ((ι i).toFun a)) = E.K.zero) →
         ∀ i : Fin r, c i = E.K.zero) ∧
    -- Part 2: Tannakian comparison isomorphism Φ_A, G-equivariance, naturality, and reconstruction η_A
    (∀ (k : FieldStruct) (E : GaloisExt k) (A : SplitEtaleAlg E),
       -- (2a) |Π(A)| = A.deg
       (∃ (toHom : Fin A.deg → KAlgHom A.alg E.toKAlg)
          (ofHom : KAlgHom A.alg E.toKAlg → Fin A.deg),
          (∀ i, ofHom (toHom i) = i) ∧ (∀ ι, toHom (ofHom ι) = ι)) ∧
       -- (2b) Φ_A : A ⊗_k K → Map(Π(A), K) is bijective and G-equivariant
       (IsBijective (evalComparison E A.alg)) ∧
       (∀ (σ : Fin E.G.order) (l : List (A.alg.Carrier × E.K.Carrier)),
          evalComparison E A.alg (Quot.mk (TensorRel A.alg E.toFieldExt) (rawTensorAct A.alg E σ l)) =
          semilinAction E (KAlgHom A.alg E.toKAlg) (piAction E A.alg) σ
            (evalComparison E A.alg (Quot.mk (TensorRel A.alg E.toFieldExt) l))) ∧
       -- (2c) Naturality of Φ in A
       (∀ (B : SplitEtaleAlg E) (f : KAlgHom A.alg B.alg)
          (l : List (A.alg.Carrier × E.K.Carrier)) (ι : KAlgHom B.alg E.toKAlg),
          evalComparison E B.alg
            (Quot.mk (TensorRel B.alg E.toFieldExt) (l.map (fun p => (f.toFun p.1, p.2)))) ι =
          evalComparison E A.alg
            (Quot.mk (TensorRel A.alg E.toFieldExt) l) (KAlgHom.comp ι f)) ∧
       -- (2d) Tannakian reconstruction η_A : A → Map_G(Π(A), K) is bijective
       (IsBijective (reconMap E A.alg).toFun)) ∧
    -- Part 3: Galois / Tannakian descent for finite G-sets
    (∀ (k : FieldStruct) (E : GaloisExt k) (X : FinGSet E.G),
       -- (3a) Ψ_X : Map_G(X, K) ⊗_k K → Map(X, K) is bijective
       (IsBijective (descentComparison E X)) ∧
       -- (3b) Map_G(X, K) is K-split finite étale of degree X.size
       (∃ S : SplitEtaleAlg E, S.alg = MapGAlg E (Fin X.size) X.act ∧ S.deg = X.size) ∧
       -- (3c) G-equivariant bijection X ≃ Hom_{k-Alg}(Map_G(X, K), K)
       (∃ (ev : Fin X.size → KAlgHom (MapGAlg E (Fin X.size) X.act) E.toKAlg),
          (∀ x f, (ev x).toFun f = f.val x) ∧
          IsBijective ev ∧
          (∀ σ x, ev (X.act σ x) = piAction E (MapGAlg E (Fin X.size) X.act) σ (ev x)))) ∧
    -- Part 4: Concrete non-degenerate instantiation (ℚ(√2)/ℚ, G = ℤ/2ℤ)
    (∃ (k : FieldStruct) (E : GaloisExt k) (A : SplitEtaleAlg E),
       E.G.order = 2 ∧ A.deg = 2 ∧
       ∃ ι1 ι2 : KAlgHom A.alg E.toKAlg, ∃ a : A.alg.Carrier, ι1.toFun a ≠ ι2.toFun a) := by
  sorry

end OMA.S_mo_320766
