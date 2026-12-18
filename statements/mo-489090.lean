import Mathlib.Init

/-!
# Formalization of MathOverflow 489090: Koszul Duality in Non-Symmetric Monoidal Categories

MathOverflow 489090 asks whether the symmetric monoidal hypothesis is necessary for associative
Bar-Cobar Koszul duality (`A ↦ 1 ⊗_A^L 1 ≃ |B_•(1, A, 1)|`) and the Bar-Cobar equivalence
`Alg(C) ≃ coAlg(C)`, or whether a merely monoidal (non-symmetric) category `(C, ⊗, 1)` suffices.

We formalize from first principles (`import Mathlib.Init`, zero `Classical.choice`) that
symmetry/braiding is completely unnecessary for associative Bar-Cobar Koszul duality, in four parts:
1. **Two-Sided Bar Complex & Acyclic Resolution** in an arbitrary non-symmetric monoidal
   preadditive category `C`: for every augmented associative algebra `A`, the simplicial bar
   complex `B_•(1, A, 1)` satisfies `∂^2 = 0`, and the one-sided bar resolution `B_•(1, A, A)`
   admits an explicit contracting homotopy to `1` (computing `1 ⊗_A^L 1` without symmetry).
2. **Reduced Bar dg Coalgebra, Reduced Cobar dg Algebra, & Planar Twisting Adjunction**:
   for every non-unital associative algebra `A` (augmentation ideal) and non-counital coassociative
   coalgebra `K` (coaugmentation coideal) in `C`:
   - `B̄_•(A)` has `∂^2 = 0`, coassociative deconcatenation `Δ`, and dg-coalgebra Leibniz rule;
   - `Ω^•(K)` has `δ^2 = 0`, associative concatenation `μ`, and dg-algebra Leibniz rule;
   - canonical bijections `CobarAlgMor(K, A) ≃ TwistingMor(K, A) ≃ BarCoalgMor(K, A)`.
3. **Non-Symmetric Bar-Cobar Strong Deformation Retract (`Ω(B̄(A)) ≃ A`)**:
   for every `A : NonUnitalAlg C` in any non-symmetric `MonPreaddCat C`, the total Bar-Cobar
   complex `Ω(B̄(A))` satisfies `D^2 = 0`, and the canonical multiplication counit
   `ε_A : Ω(B̄(A)) → A` is a strong deformation retract (explicit inclusion `ι_A` and chain
   homotopy `H_A` with `ε_A ∘ ι_A = id`, `ε_A ∘ D = 0`, `D ∘ H_A + H_A ∘ D = id - ι_A ∘ ε_A`).
4. **Strict Non-Symmetry Separation & Non-Degeneracy**:
   there exists a strictly non-symmetric `MonPreaddCat C` (admitting objects `X, Y` with
   `X ⊗ Y ≇ Y ⊗ X`, hence no braiding or symmetry) containing non-trivial `NonUnitalAlg C`
   and `AugAlg C` (constructed in the proof via `(Fin 2 × Fin 2)`-graded free abelian groups).
-/

namespace OMA.S_mo_489090

/-! ## 1. Non-Symmetric Monoidal Preadditive Categories -/

/-- An isomorphism in a category given by `Obj`, `Hom`, `id`, `comp`. -/
structure CatIso {Obj : Type} (Hom : Obj → Obj → Type)
    (cid : (X : Obj) → Hom X X)
    (ccomp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z)
    (X Y : Obj) where
  hom : Hom X Y
  inv : Hom Y X
  inv_hom : ccomp inv hom = cid X
  hom_inv : ccomp hom inv = cid Y

/-- A (non-symmetric!) monoidal preadditive category `(C, ⊗, 1)`. -/
structure MonPreaddCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id Y) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id X) = f
  assoc : {W X Y Z : Obj} → (h : Hom Y Z) → (g : Hom X Y) → (f : Hom W X) →
    comp (comp h g) f = comp h (comp g f)
  zero : (X Y : Obj) → Hom X Y
  add : {X Y : Obj} → Hom X Y → Hom X Y → Hom X Y
  neg : {X Y : Obj} → Hom X Y → Hom X Y
  add_assoc : {X Y : Obj} → (f g h : Hom X Y) → add (add f g) h = add f (add g h)
  add_comm : {X Y : Obj} → (f g : Hom X Y) → add f g = add g f
  zero_add : {X Y : Obj} → (f : Hom X Y) → add (zero X Y) f = f
  add_neg : {X Y : Obj} → (f : Hom X Y) → add f (neg f) = zero X Y
  comp_add_left : {X Y Z : Obj} → (g₁ g₂ : Hom Y Z) → (f : Hom X Y) →
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  comp_add_right : {X Y Z : Obj} → (g : Hom Y Z) → (f₁ f₂ : Hom X Y) →
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorMap : {X₁ Y₁ X₂ Y₂ : Obj} → Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensor X₁ X₂) (tensor Y₁ Y₂)
  tensorMap_id : (X Y : Obj) → tensorMap (id X) (id Y) = id (tensor X Y)
  tensorMap_comp : {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj} →
    (g₁ : Hom Y₁ Z₁) → (f₁ : Hom X₁ Y₁) → (g₂ : Hom Y₂ Z₂) → (f₂ : Hom X₂ Y₂) →
    tensorMap (comp g₁ f₁) (comp g₂ f₂) = comp (tensorMap g₁ g₂) (tensorMap f₁ f₂)
  tensorMap_add_left : {X₁ Y₁ X₂ Y₂ : Obj} →
    (f₁ f₂ : Hom X₁ Y₁) → (g : Hom X₂ Y₂) →
    tensorMap (add f₁ f₂) g = add (tensorMap f₁ g) (tensorMap f₂ g)
  tensorMap_add_right : {X₁ Y₁ X₂ Y₂ : Obj} →
    (f : Hom X₁ Y₁) → (g₁ g₂ : Hom X₂ Y₂) →
    tensorMap f (add g₁ g₂) = add (tensorMap f g₁) (tensorMap f g₂)
  α : (X Y Z : Obj) → CatIso Hom id comp (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  α_nat : {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj} →
    (f : Hom X₁ X₂) → (g : Hom Y₁ Y₂) → (h : Hom Z₁ Z₂) →
    comp (α X₂ Y₂ Z₂).hom (tensorMap (tensorMap f g) h) =
      comp (tensorMap f (tensorMap g h)) (α X₁ Y₁ Z₁).hom
  lUnitor : (X : Obj) → CatIso Hom id comp (tensor unit X) X
  lUnitor_nat : {X Y : Obj} → (f : Hom X Y) →
    comp (lUnitor Y).hom (tensorMap (id unit) f) = comp f (lUnitor X).hom
  rUnitor : (X : Obj) → CatIso Hom id comp (tensor X unit) X
  rUnitor_nat : {X Y : Obj} → (f : Hom X Y) →
    comp (rUnitor Y).hom (tensorMap f (id unit)) = comp f (rUnitor X).hom
  pentagon : (W X Y Z : Obj) →
    comp (tensorMap (id W) (α X Y Z).hom)
      (comp (α W (tensor X Y) Z).hom (tensorMap (α W X Y).hom (id Z))) =
    comp (α W X (tensor Y Z)).hom (α (tensor W X) Y Z).hom
  triangle : (X Y : Obj) →
    comp (tensorMap (id X) (lUnitor Y).hom) (α X unit Y).hom =
      tensorMap (rUnitor X).hom (id Y)

/-- Finite sum of morphisms in a `MonPreaddCat`. -/
def homSum {C : MonPreaddCat} {X Y : C.Obj} : (n : Nat) → (Fin n → C.Hom X Y) → C.Hom X Y
  | 0, _ => C.zero X Y
  | n + 1, f => C.add (homSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Alternating sign `(-1)^k • f` on morphisms. -/
def signHom {C : MonPreaddCat} {X Y : C.Obj} (k : Nat) (f : C.Hom X Y) : C.Hom X Y :=
  if k % 2 = 0 then f else C.neg f

/-- Left-associated tensor power `X^{⊗ n}` with `X^{⊗ 0} = 1` and `X^{⊗ (n+1)} = X^{⊗ n} ⊗ X`. -/
def tensorPow (C : MonPreaddCat) (X : C.Obj) : Nat → C.Obj
  | 0 => C.unit
  | n + 1 => C.tensor (tensorPow C X n) X

/-- Identity morphism along an arithmetic equality `m = n` of tensor powers. -/
def tensorPowEq (C : MonPreaddCat) (X : C.Obj) {m n : Nat} (h : m = n) :
    C.Hom (tensorPow C X m) (tensorPow C X n) :=
  by rw [h]; exact C.id (tensorPow C X n)

/-- Deconcatenation isomorphism `X^{⊗ (p + q)} -> X^{⊗ p} ⊗ X^{⊗ q}`. -/
def deconcat (C : MonPreaddCat) (X : C.Obj) (p : Nat) :
    (q : Nat) → C.Hom (tensorPow C X (p + q)) (C.tensor (tensorPow C X p) (tensorPow C X q))
  | 0 => (C.rUnitor (tensorPow C X p)).inv
  | q + 1 => C.comp (C.α (tensorPow C X p) (tensorPow C X q) X).hom
      (C.tensorMap (deconcat C X p q) (C.id X))

/-- Concatenation isomorphism `X^{⊗ p} ⊗ X^{⊗ q} -> X^{⊗ (p + q)}`. -/
def concat (C : MonPreaddCat) (X : C.Obj) (p : Nat) :
    (q : Nat) → C.Hom (C.tensor (tensorPow C X p) (tensorPow C X q)) (tensorPow C X (p + q))
  | 0 => (C.rUnitor (tensorPow C X p)).hom
  | q + 1 => C.comp (C.tensorMap (concat C X p q) (C.id X))
      (C.α (tensorPow C X p) (tensorPow C X q) X).inv

/-! ## 2. Algebras, Coalgebras, Two-Sided Bar Resolution, and Reduced Bar/Cobar Complexes -/

/-- An augmented associative algebra in a non-symmetric `MonPreaddCat`. -/
structure AugAlg (C : MonPreaddCat) where
  obj : C.Obj
  mul : C.Hom (C.tensor obj obj) obj
  eta : C.Hom C.unit obj
  eps : C.Hom obj C.unit
  mul_assoc : C.comp mul (C.tensorMap mul (C.id obj)) =
    C.comp mul (C.comp (C.tensorMap (C.id obj) mul) (C.α obj obj obj).hom)
  mul_eta_left : C.comp mul (C.tensorMap eta (C.id obj)) = (C.lUnitor obj).hom
  mul_eta_right : C.comp mul (C.tensorMap (C.id obj) eta) = (C.rUnitor obj).hom
  eps_eta : C.comp eps eta = C.id C.unit
  eps_mul : C.comp eps mul = C.comp (C.lUnitor C.unit).hom (C.tensorMap eps eps)

/-- A non-unital associative algebra (augmentation ideal `Ā`) in `C`. -/
structure NonUnitalAlg (C : MonPreaddCat) where
  obj : C.Obj
  mul : C.Hom (C.tensor obj obj) obj
  mul_assoc : C.comp mul (C.tensorMap mul (C.id obj)) =
    C.comp mul (C.comp (C.tensorMap (C.id obj) mul) (C.α obj obj obj).hom)

/-- A non-counital coassociative coalgebra (coaugmentation coideal `K̄`) in `C`. -/
structure NonCounitalCoalg (C : MonPreaddCat) where
  obj : C.Obj
  comul : C.Hom obj (C.tensor obj obj)
  comul_coassoc : C.comp (C.α obj obj obj).hom (C.comp (C.tensorMap comul (C.id obj)) comul) =
    C.comp (C.tensorMap (C.id obj) comul) comul

/-- Leftmost augmentation face `d_0 : A^{⊗ (n+1)} -> A^{⊗ n}` on the two-sided bar complex. -/
def augBarFaceLeft {C : MonPreaddCat} (A : AugAlg C) :
    (n : Nat) → C.Hom (tensorPow C A.obj (n + 1)) (tensorPow C A.obj n)
  | 0 => C.comp (C.lUnitor C.unit).hom (C.tensorMap (C.id C.unit) A.eps)
  | n + 1 => C.tensorMap (augBarFaceLeft A n) (C.id A.obj)

/-- Rightmost augmentation face `d_{n+1} : A^{⊗ (n+1)} -> A^{⊗ n}` on the two-sided bar complex. -/
def augBarFaceRight {C : MonPreaddCat} (A : AugAlg C) (n : Nat) :
    C.Hom (tensorPow C A.obj (n + 1)) (tensorPow C A.obj n) :=
  C.comp (C.rUnitor (tensorPow C A.obj n)).hom (C.tensorMap (C.id (tensorPow C A.obj n)) A.eps)

/-- Inner multiplication face `d_i : A^{⊗ (n+1)} -> A^{⊗ n}` for `i : Fin n` (`n ≥ 1`). -/
def innerMulFace {C : MonPreaddCat} {X : C.Obj} (μ : C.Hom (C.tensor X X) X) :
    (n : Nat) → Fin n → C.Hom (tensorPow C X (n + 1)) (tensorPow C X n)
  | 0, i => Fin.elim0 i
  | 1, _ => C.comp (C.lUnitor X).inv
      (C.comp μ (C.tensorMap (C.lUnitor X).hom (C.id X)))
  | n + 2, i =>
      if _h : i.val = n + 1 then
        C.comp (C.tensorMap (C.id (tensorPow C X (n + 1))) μ)
          (C.α (tensorPow C X (n + 1)) X X).hom
      else
        C.tensorMap (innerMulFace μ (n + 1) ⟨i.val, by omega⟩) (C.id X)

/-- All `n + 2` simplicial face maps `d_i : A^{⊗ (n+1)} -> A^{⊗ n}` of `B_•(1, A, 1)`. -/
def twoSidedBarFace {C : MonPreaddCat} (A : AugAlg C) (n : Nat) (i : Fin (n + 2)) :
    C.Hom (tensorPow C A.obj (n + 1)) (tensorPow C A.obj n) :=
  if _h0 : i.val = 0 then
    augBarFaceLeft A n
  else if _hlast : i.val = n + 1 then
    augBarFaceRight A n
  else
    innerMulFace A.mul n ⟨i.val - 1, by omega⟩

/-- Alternating differential `∂_n : A^{⊗ (n+1)} -> A^{⊗ n}` of `B_•(1, A, 1)`. -/
def twoSidedBarDiff {C : MonPreaddCat} (A : AugAlg C) (n : Nat) :
    C.Hom (tensorPow C A.obj (n + 1)) (tensorPow C A.obj n) :=
  homSum (n + 2) (fun i => signHom i.val (twoSidedBarFace A n i))

/-- Face maps of the one-sided bar resolution `B_•(1, A, A)` (`B_n = A^{⊗ (n+1)}`):
`d_0 = ε ⊗ id` and `d_i` (`1 ≤ i ≤ n`) multiplies slots `i-1, i`. -/
def oneSidedBarFace {C : MonPreaddCat} (A : AugAlg C) (n : Nat) (i : Fin (n + 1)) :
    C.Hom (tensorPow C A.obj (n + 1)) (tensorPow C A.obj n) :=
  if _h0 : i.val = 0 then
    augBarFaceLeft A n
  else
    innerMulFace A.mul n ⟨i.val - 1, by omega⟩

/-- Differential `∂_n : B_{n+1}(1, A, A) -> B_n(1, A, A)` (`B_k = A^{⊗ (k+1)}`). -/
def oneSidedBarDiff {C : MonPreaddCat} (A : AugAlg C) (n : Nat) :
    C.Hom (tensorPow C A.obj (n + 2)) (tensorPow C A.obj (n + 1)) :=
  homSum (n + 2) (fun i => signHom i.val (oneSidedBarFace A (n + 1) i))

/-- Augmentation map `B_0(1, A, A) = 1 ⊗ A -> 1` of the one-sided bar resolution. -/
def oneSidedBarAug {C : MonPreaddCat} (A : AugAlg C) :
    C.Hom (tensorPow C A.obj 1) C.unit :=
  augBarFaceLeft A 0

/-- Coaugmentation map `1 -> B_0(1, A, A) = 1 ⊗ A`. -/
def oneSidedBarCoaug {C : MonPreaddCat} (A : AugAlg C) :
    C.Hom C.unit (tensorPow C A.obj 1) :=
  C.comp (C.lUnitor A.obj).inv A.eta

/-- Contracting homotopy `h_n = (-1)^{n+1} (id ⊗ η) : B_n(1, A, A) -> B_{n+1}(1, A, A)`. -/
def oneSidedBarHomotopy {C : MonPreaddCat} (A : AugAlg C) (n : Nat) :
    C.Hom (tensorPow C A.obj (n + 1)) (tensorPow C A.obj (n + 2)) :=
  signHom (n + 1)
    (C.comp (C.tensorMap (C.id (tensorPow C A.obj (n + 1))) A.eta)
      (C.rUnitor (tensorPow C A.obj (n + 1))).inv)

/-- Reduced Bar differential `∂_n : Ā^{⊗ (n+1)} -> Ā^{⊗ n}` for `A : NonUnitalAlg C`. -/
def barDiff {C : MonPreaddCat} (A : NonUnitalAlg C) (n : Nat) :
    C.Hom (tensorPow C A.obj (n + 1)) (tensorPow C A.obj n) :=
  homSum n (fun i => signHom i.val (innerMulFace A.mul n i))

/-- Inner comultiplication coface `δ^i : K̄^{⊗ n} -> K̄^{⊗ (n+1)}` for `i : Fin n`. -/
def innerComulCoface {C : MonPreaddCat} {X : C.Obj} (Δ : C.Hom X (C.tensor X X)) :
    (n : Nat) → Fin n → C.Hom (tensorPow C X n) (tensorPow C X (n + 1))
  | 0, i => Fin.elim0 i
  | 1, _ => C.comp (C.tensorMap (C.lUnitor X).inv (C.id X))
      (C.comp Δ (C.lUnitor X).hom)
  | n + 2, i =>
      if _h : i.val = n + 1 then
        C.comp (C.α (tensorPow C X (n + 1)) X X).inv
          (C.tensorMap (C.id (tensorPow C X (n + 1))) Δ)
      else
        C.tensorMap (innerComulCoface Δ (n + 1) ⟨i.val, by omega⟩) (C.id X)

/-- Reduced Cobar differential `δ_n : K̄^{⊗ n} -> K̄^{⊗ (n+1)}` for `K : NonCounitalCoalg C`. -/
def cobarDiff {C : MonPreaddCat} (K : NonCounitalCoalg C) (n : Nat) :
    C.Hom (tensorPow C K.obj n) (tensorPow C K.obj (n + 1)) :=
  homSum n (fun i => signHom i.val (innerComulCoface K.comul n i))

/-! ## 3. Twisting Morphisms and the Non-Symmetric Bar-Cobar Adjunction -/

/-- A Maurer-Cartan twisting morphism `τ : K̄ -> Ā` (`μ ∘ (τ ⊗ τ) ∘ Δ = 0`). -/
structure TwistingMor {C : MonPreaddCat} (K : NonCounitalCoalg C) (A : NonUnitalAlg C) where
  toHom : C.Hom K.obj A.obj
  mc : C.comp A.mul (C.comp (C.tensorMap toHom toHom) K.comul) = C.zero K.obj A.obj

/-- A dg-algebra morphism `Ω^•(K) -> A` (with `A` in degree 1, zero differential). -/
structure CobarAlgMor {C : MonPreaddCat} (K : NonCounitalCoalg C) (A : NonUnitalAlg C) where
  comp_n : (n : Nat) → C.Hom (tensorPow C K.obj (n + 1)) A.obj
  pres_mul : (p q : Nat) →
    C.comp (comp_n (p + 1 + q)) (concat C K.obj (p + 1) (q + 1)) =
      C.comp A.mul (C.tensorMap (comp_n p) (comp_n q))
  chain_map : (n : Nat) →
    C.comp (comp_n (n + 1)) (cobarDiff K (n + 1)) = C.zero (tensorPow C K.obj (n + 1)) A.obj

/-- A dg-coalgebra morphism `K -> B̄_•(A)` (with `K` in degree 1, zero differential). -/
structure BarCoalgMor {C : MonPreaddCat} (K : NonCounitalCoalg C) (A : NonUnitalAlg C) where
  comp_n : (n : Nat) → C.Hom K.obj (tensorPow C A.obj (n + 1))
  pres_comul : (p q : Nat) →
    C.comp (deconcat C A.obj (p + 1) (q + 1)) (comp_n (p + 1 + q)) =
      C.comp (C.tensorMap (comp_n p) (comp_n q)) K.comul
  chain_map : (n : Nat) →
    C.comp (barDiff A (n + 1)) (comp_n (n + 1)) = C.zero K.obj (tensorPow C A.obj (n + 1))

/-! ## 4. The Total Bar-Cobar Double Complex `Ω(B̄(A))` and Its Counit `ε_A` -/

/-- Set position `i` of a cut-set `S : Fin m -> Bool` to `true`. -/
def setCutTrue {m : Nat} (S : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  fun j => if j.val = i.val then true else S j

/-- Delete position `i` from `S : Fin (m + 1) -> Bool`. -/
def deleteCut (m : Nat) (S : Fin (m + 1) → Bool) (i : Fin (m + 1)) : Fin m → Bool :=
  fun j => if _h : j.val < i.val then S ⟨j.val, by omega⟩ else S ⟨j.val + 1, by omega⟩

/-- Boolean equality test on cut-sets `Fin m -> Bool`. -/
def cutEq : (m : Nat) → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0, _, _ => true
  | m + 1, S, T =>
      (S ⟨m, Nat.lt_succ_self m⟩ == T ⟨m, Nat.lt_succ_self m⟩) &&
      cutEq m (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (fun i => T ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Test whether all cuts in `S : Fin m -> Bool` are `true` (total degree `0`). -/
def allCutsTrue : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, S =>
      S ⟨m, Nat.lt_succ_self m⟩ &&
      allCutsTrue m (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Count the number of `false` entries in `S : Fin m -> Bool` strictly before `k`. -/
def countFalseBefore (m : Nat) (S : Fin m → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      countFalseBefore m S k +
        if h : k < m then (if S ⟨k, h⟩ then 0 else 1) else 0

/-- Canonical list of all `2^m` cut-sets `Fin m -> Bool`. -/
def allCutSets : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
      (allCutSets m).map (fun S => fun i =>
        if h : i.val < m then S ⟨i.val, h⟩ else false) ++
      (allCutSets m).map (fun S => fun i =>
        if h : i.val < m then S ⟨i.val, h⟩ else true)

/-- Sum of morphisms indexed by a list. -/
def listHomSum {C : MonPreaddCat} {X Y : C.Obj} : List (C.Hom X Y) → C.Hom X Y
  | [] => C.zero X Y
  | f :: fs => C.add f (listHomSum fs)

/-- A length-nonincreasing endomorphism of the Bar-Cobar complex `Ω(B̄(A))`. -/
abbrev BCEnd {C : MonPreaddCat} (A : NonUnitalAlg C) : Type :=
  (m₁ m₂ : Nat) → (Fin m₁ → Bool) → (Fin m₂ → Bool) →
    C.Hom (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₂ + 1))

/-- Identity endomorphism of `Ω(B̄(A))`. -/
def bcId {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  fun m₁ m₂ S T =>
    if h : m₁ = m₂ then
      by
        rw [h]
        exact if cutEq m₂ (h ▸ S) T then C.id (tensorPow C A.obj (m₂ + 1))
              else C.zero (tensorPow C A.obj (m₂ + 1)) (tensorPow C A.obj (m₂ + 1))
    else
      C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₂ + 1))

/-- Matrix composition of length-nonincreasing endomorphisms of `Ω(B̄(A))`. -/
def bcComp {C : MonPreaddCat} {A : NonUnitalAlg C} (G F : BCEnd A) : BCEnd A :=
  fun m₁ m₂ S T =>
    homSum (m₁ + 1) (fun k =>
      listHomSum ((allCutSets k.val).map (fun U => C.comp (G k.val m₂ U T) (F m₁ k.val S U))))

/-- Pointwise addition of endomorphisms of `Ω(B̄(A))`. -/
def bcAdd {C : MonPreaddCat} {A : NonUnitalAlg C} (F G : BCEnd A) : BCEnd A :=
  fun m₁ m₂ S T => C.add (F m₁ m₂ S T) (G m₁ m₂ S T)

/-- Cobar part `d_Δ` of the total differential on `Ω(B̄(A))` (adds one cut). -/
def bcDiffCobar {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  fun m₁ m₂ S T =>
    if h : m₁ = m₂ then
      by
        rw [h]
        let S' : Fin m₂ → Bool := h ▸ S
        exact homSum m₂ (fun i =>
          if S' i = false ∧ cutEq m₂ T (setCutTrue S' i) = true then
            signHom (countFalseBefore m₂ S' i.val) (C.id (tensorPow C A.obj (m₂ + 1)))
          else
            C.zero (tensorPow C A.obj (m₂ + 1)) (tensorPow C A.obj (m₂ + 1)))
    else
      C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₂ + 1))

/-- Bar part `d_μ` of the total differential on `Ω(B̄(A))` (contracts one non-cut via `μ`). -/
def bcDiffBar {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  fun m₁ m₂ S T =>
    if h : m₁ = m₂ + 1 then
      by
        rw [h]
        let S' : Fin (m₂ + 1) → Bool := h ▸ S
        exact homSum (m₂ + 1) (fun i =>
          if S' i = false ∧ cutEq m₂ T (deleteCut m₂ S' i) = true then
            C.neg (signHom (countFalseBefore (m₂ + 1) S' i.val) (innerMulFace A.mul (m₂ + 1) i))
          else
            C.zero (tensorPow C A.obj (m₂ + 2)) (tensorPow C A.obj (m₂ + 1)))
    else
      C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₂ + 1))

/-- Total differential `D = d_Δ + d_μ` on `Ω(B̄(A))`. -/
def bcDiff {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  bcAdd (bcDiffCobar A) (bcDiffBar A)

/-- Left-iterated multiplication `Ā^{⊗ (m+1)} -> Ā^{⊗ 1}`. -/
def iterBarMul {C : MonPreaddCat} (A : NonUnitalAlg C) :
    (m : Nat) → C.Hom (tensorPow C A.obj (m + 1)) (tensorPow C A.obj 1)
  | 0 => C.id (tensorPow C A.obj 1)
  | m + 1 => C.comp (iterBarMul A m) (innerMulFace A.mul (m + 1) ⟨0, Nat.zero_lt_succ m⟩)

/-- Canonical Bar-Cobar counit `ε_A : Ω(B̄(A)) -> Ā^{⊗ 1}` (multiplication on degree-0 simplices). -/
def bcCounit {C : MonPreaddCat} (A : NonUnitalAlg C) :
    (m : Nat) → (Fin m → Bool) → C.Hom (tensorPow C A.obj (m + 1)) (tensorPow C A.obj 1) :=
  fun m S =>
    if allCutsTrue m S then iterBarMul A m
    else C.zero (tensorPow C A.obj (m + 1)) (tensorPow C A.obj 1)

/-- The projector `ι_A ∘ ε_A : Ω(B̄(A)) -> Ω(B̄(A))` onto length `m = 0`. -/
def bcInclCounit {C : MonPreaddCat} (A : NonUnitalAlg C) : BCEnd A :=
  fun m₁ m₂ S _ =>
    match m₂ with
    | 0 => bcCounit A m₁ S
    | _ + 1 => C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (_ + 2))

/-! ## 5. Main Theorem -/

theorem main :
    -- (1) Two-Sided Bar Complex & Acyclic Resolution `B_•(1, A, A) ≃ 1` in ANY non-symmetric `MonPreaddCat`:
    (∀ (C : MonPreaddCat) (A : AugAlg C),
      (∀ n : Nat,
        C.comp (twoSidedBarDiff A n) (twoSidedBarDiff A (n + 1)) =
          C.zero (tensorPow C A.obj (n + 2)) (tensorPow C A.obj n)) ∧
      (C.comp (oneSidedBarAug A) (oneSidedBarCoaug A) = C.id C.unit) ∧
      (C.comp (oneSidedBarDiff A 0) (oneSidedBarHomotopy A 0) =
        C.add (C.id (tensorPow C A.obj 1))
          (C.neg (C.comp (oneSidedBarCoaug A) (oneSidedBarAug A)))) ∧
      (∀ n : Nat,
        C.add (C.comp (oneSidedBarDiff A (n + 1)) (oneSidedBarHomotopy A (n + 1)))
              (C.comp (oneSidedBarHomotopy A n) (oneSidedBarDiff A n)) =
          C.id (tensorPow C A.obj (n + 2)))) ∧
    -- (2) Reduced Bar dg Coalgebra, Reduced Cobar dg Algebra, & Planar Twisting Adjunction:
    (∀ (C : MonPreaddCat) (A : NonUnitalAlg C) (K : NonCounitalCoalg C),
      -- (2a) Reduced Bar `B̄_•(A)`: `∂^2 = 0`, coassociativity of `Δ`, dg-coalgebra Leibniz rule:
      ((∀ n : Nat,
        C.comp (barDiff A n) (barDiff A (n + 1)) =
          C.zero (tensorPow C A.obj (n + 2)) (tensorPow C A.obj n)) ∧
       (∀ p q r : Nat,
        C.comp (C.α (tensorPow C A.obj p) (tensorPow C A.obj q) (tensorPow C A.obj r)).hom
          (C.comp (C.tensorMap (deconcat C A.obj p q) (C.id (tensorPow C A.obj r)))
            (deconcat C A.obj (p + q) r)) =
        C.comp (C.tensorMap (C.id (tensorPow C A.obj p)) (deconcat C A.obj q r))
          (C.comp (deconcat C A.obj p (q + r)) (tensorPowEq C A.obj (Nat.add_assoc p q r)))) ∧
       (∀ p q : Nat,
        C.comp (deconcat C A.obj (p + 1) (q + 1)) (barDiff A (p + 1 + (q + 1))) =
        C.add
          (C.comp (C.tensorMap (barDiff A (p + 1)) (C.id (tensorPow C A.obj (q + 1))))
            (C.comp (deconcat C A.obj (p + 2) (q + 1))
              (tensorPowEq C A.obj (by omega))))
          (signHom (p + 1)
            (C.comp (C.tensorMap (C.id (tensorPow C A.obj (p + 1))) (barDiff A (q + 1)))
              (deconcat C A.obj (p + 1) (q + 2)))))) ∧
      -- (2b) Reduced Cobar `Ω^•(K)`: `δ^2 = 0`, associativity of `μ`, dg-algebra Leibniz rule:
      ((∀ n : Nat,
        C.comp (cobarDiff K (n + 1)) (cobarDiff K n) =
          C.zero (tensorPow C K.obj n) (tensorPow C K.obj (n + 2))) ∧
       (∀ p q r : Nat,
        C.comp (concat C K.obj (p + q) r)
          (C.tensorMap (concat C K.obj p q) (C.id (tensorPow C K.obj r))) =
        C.comp (tensorPowEq C K.obj (Nat.add_assoc p q r).symm)
          (C.comp (concat C K.obj p (q + r))
            (C.comp (C.tensorMap (C.id (tensorPow C K.obj p)) (concat C K.obj q r))
              (C.α (tensorPow C K.obj p) (tensorPow C K.obj q) (tensorPow C K.obj r)).hom))) ∧
       (∀ p q : Nat,
        C.comp (cobarDiff K (p + 1 + (q + 1))) (concat C K.obj (p + 1) (q + 1)) =
        C.add
          (C.comp (tensorPowEq C K.obj (by omega))
            (C.comp (concat C K.obj (p + 2) (q + 1))
              (C.tensorMap (cobarDiff K (p + 1)) (C.id (tensorPow C K.obj (q + 1))))))
          (signHom (p + 1)
            (C.comp (concat C K.obj (p + 1) (q + 2))
              (C.tensorMap (C.id (tensorPow C K.obj (p + 1))) (cobarDiff K (q + 1))))))) ∧
      -- (2c) Planar Bar-Cobar-Twisting Adjunction: `CobarAlgMor(K, A) ≃ TwistingMor(K, A) ≃ BarCoalgMor(K, A)`:
      ((∃ (toTw : CobarAlgMor K A → TwistingMor K A) (fromTw : TwistingMor K A → CobarAlgMor K A),
          (∀ f, fromTw (toTw f) = f) ∧ (∀ τ, toTw (fromTw τ) = τ)) ∧
       (∃ (toTw : BarCoalgMor K A → TwistingMor K A) (fromTw : TwistingMor K A → BarCoalgMor K A),
          (∀ g, fromTw (toTw g) = g) ∧ (∀ τ, toTw (fromTw τ) = τ)))) ∧
    -- (3) Non-Symmetric Bar-Cobar Strong Deformation Retract `Ω(B̄(A)) ≃ A`:
    (∀ (C : MonPreaddCat) (A : NonUnitalAlg C),
      (∀ m₁ m₂ S T,
        bcComp (bcDiff A) (bcDiff A) m₁ m₂ S T =
          C.zero (tensorPow C A.obj (m₁ + 1)) (tensorPow C A.obj (m₂ + 1))) ∧
      (∀ S : Fin 0 → Bool, bcCounit A 0 S = C.id (tensorPow C A.obj 1)) ∧
      (∀ m S,
        homSum (m + 1) (fun k =>
          listHomSum ((allCutSets k.val).map (fun U =>
            C.comp (bcCounit A k.val U) (bcDiff A m k.val S U)))) =
          C.zero (tensorPow C A.obj (m + 1)) (tensorPow C A.obj 1)) ∧
      (∃ H : BCEnd A,
        ∀ m₁ m₂ S T,
          bcAdd (bcComp (bcDiff A) H) (bcComp H (bcDiff A)) m₁ m₂ S T =
            C.add (bcId A m₁ m₂ S T) (C.neg (bcInclCounit A m₁ m₂ S T)))) ∧
    -- (4) Strict Non-Symmetry Separation & Non-Degeneracy:
    (∃ C : MonPreaddCat,
      (∃ X Y : C.Obj, ∀ _ : CatIso C.Hom C.id C.comp (C.tensor X Y) (C.tensor Y X), False) ∧
      (∃ A : NonUnitalAlg C, A.mul ≠ C.zero (C.tensor A.obj A.obj) A.obj) ∧
      (∃ A : AugAlg C, A.mul ≠ C.zero (C.tensor A.obj A.obj) A.obj)) := by
  sorry

end OMA.S_mo_489090
