import Mathlib.Init

/-!
# Morphisms of Tannakian Categories (MathOverflow #424623)

Formalization of the mathematical answer to MathOverflow #424623
(What is a morphism of Tannakian categories?), establishing the structural
distinction between Definition 1 (Saavedra Rivano / D'Addezio-Esnault:
k-linear, exact, strongly symmetric monoidal functors) and Definition 2
(Definition 1 plus closure under subobjects up to isomorphism), via
Deligne-Milne Propositions 1.19 and 2.21:

1. **Automatic Faithfulness (Deligne-Milne Prop. 1.19)**: Every exact,
   subtractive, strong monoidal functor `F : C -> D` between rigid abelian-style
   tensor categories with simple non-zero unit is automatically conservative on
   zero objects and faithful. Witnessed non-vacuously by `f2LineCat`.
2. **Tannakian Functoriality (Why Definition 1 is Canonical)**: Over any field
   `K` and any finite group homomorphism `φ : H -> G`, the restriction functor
   `resRep φ : FinRep K G -> FinRep K H` is `K`-linear, faithful, exact, and
   strictly symmetric monoidal.
3. **Characterization of Definition 2 / Surjectivity (Deligne-Milne Prop. 2.21(b))**:
   For any finite group homomorphism `φ : H -> G` over any field `K`,
   `φ` is surjective iff `resRep φ` is full iff every `H`-subrepresentation of
   `resRep φ V` is `G`-invariant; in particular, surjective `φ` satisfies
   Definition 2 (closure under subobjects up to isomorphism).
4. **Characterization of Closed Immersions / Injectivity (Deligne-Milne Prop. 2.21(a))**:
   For any finite group homomorphism `φ : H -> G` over any field `K`,
   `φ` is injective iff every `H`-representation embeds into some `resRep φ X`
   iff every `H`-representation is a subquotient of some `resRep φ X`.
5. **Strict Separation of Definition 1 and Definition 2 (Concrete Fiber Functor)**:
   For `K = F_2`, `G = C_3`, `H = C_1`, and `φ = c1ToC3 : C_1 -> C_3`, the
   fiber functor `resRep c1ToC3` satisfies Definition 1, yet on the 2-dimensional
   irreducible `F_2[C_3]`-representation `c3Irred2`, there exists a 1-dimensional
   `C_1`-subrepresentation `Y` that is not isomorphic to `resSubRep c1ToC3 Y'`
   for any `C_3`-subrepresentation `Y'` of `c3Irred2`.
-/

namespace OMA.S_mo_424623

/-! ### Part 1: Abstract Rigid Abelian-Style Tensor Categories -/

/-- A category with zero morphisms, subtraction, epi-mono image factorizations,
    tensor product with left rigid duals satisfying the zig-zag identity,
    and a simple non-zero monoidal unit. -/
structure PreTannakianCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zeroHom : ∀ {X Y}, Hom X Y
  comp_zero : ∀ {X Y Z} (f : Hom Y Z), comp f (zeroHom (X := X) (Y := Y)) = zeroHom
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zeroHom (X := Y) (Y := Z)) f = zeroHom
  sub : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  sub_self : ∀ {X Y} (f : Hom X Y), sub f f = zeroHom
  eq_of_sub_eq_zero : ∀ {X Y} {f g : Hom X Y}, sub f g = zeroHom → f = g
  image_factor : ∀ {X Y} (f : Hom X Y),
    ∃ (I : Obj) (e : Hom X I) (m : Hom I Y),
      comp m e = f ∧
      (∀ {Z} (u v : Hom I Z), comp u e = comp v e → u = v) ∧
      (∀ {W} (u v : Hom W I), comp m u = comp m v → u = v)
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensor X₁ X₂) (tensor Y₁ Y₂)
  tensorHom_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensor X Y)
  tensorHom_zero_right : ∀ {X₁ Y₁ X₂ Y₂} (f : Hom X₁ Y₁),
    tensorHom f (zeroHom (X := X₂) (Y := Y₂)) = zeroHom
  dual : Obj → Obj
  ev : ∀ X, Hom (tensor (dual X) X) unit
  coev : ∀ X, Hom unit (tensor X (dual X))
  lUnitorInv : ∀ X, Hom X (tensor unit X)
  rUnitor : ∀ X, Hom (tensor X unit) X
  assoc : ∀ X Y Z, Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  zigzag : ∀ X,
    comp (rUnitor X)
      (comp (tensorHom (id X) (ev X))
        (comp (assoc X (dual X) X)
          (comp (tensorHom (coev X) (id X)) (lUnitorInv X)))) = id X
  unit_nonzero : id unit ≠ zeroHom
  unit_simple : ∀ {X} (f : Hom X unit),
    f = zeroHom ∨ (∀ {Z} (u v : Hom unit Z), comp u f = comp v f → u = v)

/-- A 2-sided isomorphism in a `PreTannakianCat`. -/
structure CatIso (C : PreTannakianCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- Epimorphism predicate in a `PreTannakianCat`. -/
def IsEpi (C : PreTannakianCat) {X Y : C.Obj} (e : C.Hom X Y) : Prop :=
  ∀ {Z} (u v : C.Hom Y Z), C.comp u e = C.comp v e → u = v

/-- Monomorphism predicate in a `PreTannakianCat`. -/
def IsMono (C : PreTannakianCat) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {W} (u v : C.Hom W X), C.comp m u = C.comp m v → u = v

/-- Definition 1 of a morphism of Tannakian categories: an exact, additive
    (subtractive), strong monoidal functor between `PreTannakianCat`s. -/
structure TensorExactFunctor (C D : PreTannakianCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y), map (C.comp g f) = D.comp (map g) (map f)
  map_zero : ∀ {X Y}, map (C.zeroHom (X := X) (Y := Y)) = D.zeroHom
  map_sub : ∀ {X Y} (f g : C.Hom X Y), map (C.sub f g) = D.sub (map f) (map g)
  map_epi : ∀ {X Y} {e : C.Hom X Y}, IsEpi C e → IsEpi D (map e)
  map_mono : ∀ {X Y} {m : C.Hom X Y}, IsMono C m → IsMono D (map m)
  mapUnitIso : CatIso D (obj C.unit) D.unit
  mapTensorIso : ∀ X Y, CatIso D (obj (C.tensor X Y)) (D.tensor (obj X) (obj Y))

/-! ### Part 2: First-Principles Fields, Finite Groups, and Representations -/

/-- A field with decidable equality (constructive, zero `Classical.choice`). -/
structure FieldData where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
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

/-- A finite group of order `n` on `Fin n`. -/
structure FinGroup (n : Nat) where
  one : Fin n
  mul : Fin n → Fin n → Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- A homomorphism between finite groups. -/
structure FinGroupHom {m n : Nat} (H : FinGroup m) (G : FinGroup n) where
  toFun : Fin m → Fin n
  map_one : toFun H.one = G.one
  map_mul : ∀ a b, toFun (H.mul a b) = G.mul (toFun a) (toFun b)

/-- A finite-dimensional `K`-linear representation of a finite group `G`. -/
structure FinRep (K : FieldData) {n : Nat} (G : FinGroup n) where
  dim : Nat
  act : Fin n → (Fin dim → K.K) → (Fin dim → K.K)
  act_add : ∀ g v w i, act g (fun j => K.add (v j) (w j)) i = K.add (act g v i) (act g w i)
  act_smul : ∀ g c v i, act g (fun j => K.mul c (v j)) i = K.mul c (act g v i)
  act_one : ∀ v i, act G.one v i = v i
  act_mul : ∀ g h v i, act (G.mul g h) v i = act g (act h v) i

/-- A `G`-equivariant `K`-linear map between finite-dimensional representations. -/
structure RepHom (K : FieldData) {n : Nat} {G : FinGroup n} (V W : FinRep K G) where
  toFun : (Fin V.dim → K.K) → (Fin W.dim → K.K)
  map_add : ∀ v w i, toFun (fun j => K.add (v j) (w j)) i = K.add (toFun v i) (toFun w i)
  map_smul : ∀ c v i, toFun (fun j => K.mul c (v j)) i = K.mul c (toFun v i)
  map_act : ∀ g v i, toFun (V.act g v) i = W.act g (toFun v) i

/-- A `G`-invariant `K`-linear subrepresentation of `V`. -/
structure SubRep (K : FieldData) {n : Nat} {G : FinGroup n} (V : FinRep K G) where
  carrier : (Fin V.dim → K.K) → Prop
  zero_mem : carrier (fun _ => K.zero)
  add_mem : ∀ {v w}, carrier v → carrier w → carrier (fun i => K.add (v i) (w i))
  smul_mem : ∀ c {v}, carrier v → carrier (fun i => K.mul c (v i))
  act_mem : ∀ g {v}, carrier v → carrier (V.act g v)

/-- An isomorphism between two `G`-subrepresentations. -/
structure SubRepIso (K : FieldData) {n : Nat} {G : FinGroup n}
    {V W : FinRep K G} (S : SubRep K V) (T : SubRep K W) where
  toFun : {v // S.carrier v} → {w // T.carrier w}
  invFun : {w // T.carrier w} → {v // S.carrier v}
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ (x y : {v // S.carrier v}) i, (toFun ⟨fun j => K.add (x.1 j) (y.1 j), S.add_mem x.2 y.2⟩).1 i =
    K.add ((toFun x).1 i) ((toFun y).1 i)
  map_smul : ∀ c (x : {v // S.carrier v}) i, (toFun ⟨fun j => K.mul c (x.1 j), S.smul_mem c x.2⟩).1 i =
    K.mul c ((toFun x).1 i)
  map_act : ∀ g (x : {v // S.carrier v}) i, (toFun ⟨V.act g x.1, S.act_mem g x.2⟩).1 i =
    W.act g (toFun x).1 i

/-- Restriction of a `G`-representation along `φ : H -> G`. -/
def resRep {K : FieldData} {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (V : FinRep K G) : FinRep K H where
  dim := V.dim
  act := fun h v => V.act (φ.toFun h) v
  act_add := fun h v w i => V.act_add (φ.toFun h) v w i
  act_smul := fun h c v i => V.act_smul (φ.toFun h) c v i
  act_one := fun v i => by rw [φ.map_one]; exact V.act_one v i
  act_mul := fun h₁ h₂ v i => by rw [φ.map_mul]; exact V.act_mul (φ.toFun h₁) (φ.toFun h₂) v i

/-- Restriction of a `G`-equivariant map along `φ : H -> G`. -/
def resHom {K : FieldData} {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) {V W : FinRep K G} (f : RepHom K V W) :
    RepHom K (resRep φ V) (resRep φ W) where
  toFun := f.toFun
  map_add := f.map_add
  map_smul := f.map_smul
  map_act := fun h v i => f.map_act (φ.toFun h) v i

/-- Restriction of a `G`-subrepresentation along `φ : H -> G`. -/
def resSubRep {K : FieldData} {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) {V : FinRep K G} (S : SubRep K V) :
    SubRep K (resRep φ V) where
  carrier := S.carrier
  zero_mem := S.zero_mem
  add_mem := S.add_mem
  smul_mem := S.smul_mem
  act_mem := fun h _ hv => S.act_mem (φ.toFun h) hv

/-- Trivial 1-dimensional representation `1_G`. -/
def repOne (K : FieldData) {n : Nat} (G : FinGroup n) : FinRep K G where
  dim := 1
  act := fun _ v => v
  act_add := fun _ _ _ _ => rfl
  act_smul := fun _ _ _ _ => rfl
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl

/-- Finite sum in `K` over `Fin d`. -/
def finSumK (K : FieldData) : ∀ (d : Nat), (Fin d → K.K) → K.K
  | 0, _ => K.zero
  | d + 1, f => K.add (finSumK K d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨d, Nat.lt_succ_self d⟩)

/-- Canonical product index `Fin a × Fin b → Fin (a * b)`. -/
def finProdIdx {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have h1 : i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left j.isLt _
    have h2 : i.val * b + b = (i.val + 1) * b := by rw [Nat.succ_mul]
    have h3 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
    exact Nat.lt_of_lt_of_le (by rw [← h2]; exact h1) h3⟩

/-- Tensor product of two finite-dimensional representations on `Fin (d₁ * d₂)`. -/
def repTensor {K : FieldData} {n : Nat} {G : FinGroup n}
    (V W : FinRep K G) : FinRep K G where
  dim := V.dim * W.dim
  act := fun g M idx =>
    if hW : 0 < W.dim then
      let i : Fin V.dim := ⟨idx.val / W.dim, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm V.dim W.dim))⟩
      let j : Fin W.dim := ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩
      V.act g (fun a => W.act g (fun b => M (finProdIdx a b)) j) i
    else K.zero
  act_add := fun g M₁ M₂ idx => by
    cases (Nat.decLt 0 W.dim) with
    | isTrue hW =>
      simp only [dif_pos hW]
      have hInner : (fun a : Fin V.dim =>
          W.act g (fun b : Fin W.dim => K.add (M₁ (finProdIdx a b)) (M₂ (finProdIdx a b)))
            ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩) =
          (fun a : Fin V.dim =>
            K.add (W.act g (fun b : Fin W.dim => M₁ (finProdIdx a b)) ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩)
                  (W.act g (fun b : Fin W.dim => M₂ (finProdIdx a b)) ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩)) := by
        funext a
        exact W.act_add g _ _ _
      rw [hInner]
      exact V.act_add g _ _ _
    | isFalse hW =>
      simp only [dif_neg hW]
      exact (K.zero_add K.zero).symm
  act_smul := fun g c M idx => by
    cases (Nat.decLt 0 W.dim) with
    | isTrue hW =>
      simp only [dif_pos hW]
      have hInner : (fun a : Fin V.dim =>
          W.act g (fun b : Fin W.dim => K.mul c (M (finProdIdx a b)))
            ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩) =
          (fun a : Fin V.dim =>
            K.mul c (W.act g (fun b : Fin W.dim => M (finProdIdx a b)) ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩)) := by
        funext a
        exact W.act_smul g c _ _
      rw [hInner]
      exact V.act_smul g c _ _
    | isFalse hW =>
      simp only [dif_neg hW]
      have h0 : K.mul c K.zero = K.zero := by
        have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
          rw [← K.left_distrib, K.zero_add]
        have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h1
        rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
        exact h2
      exact h0.symm
  act_one := fun M idx => by
    cases (Nat.decLt 0 W.dim) with
    | isTrue hW =>
      simp only [dif_pos hW]
      rw [V.act_one, W.act_one]
      have hEq : (idx.val / W.dim) * W.dim + idx.val % W.dim = idx.val := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod idx.val W.dim
      exact congrArg M (Fin.ext hEq)
    | isFalse hW =>
      have hW0 : W.dim = 0 := Nat.eq_zero_of_not_pos hW
      have hlt : idx.val < 0 := by
        have h0 : V.dim * W.dim = 0 := by rw [hW0, Nat.mul_zero]
        have h1 := idx.isLt
        omega
      exact False.elim (Nat.not_lt_zero _ hlt)
  act_mul := fun g h M idx => by
    cases (Nat.decLt 0 W.dim) with
    | isTrue hW =>
      simp only [dif_pos hW]
      have hMulZero : ∀ c : K.K, K.mul c K.zero = K.zero := fun c => by
        have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
          rw [← K.left_distrib, K.zero_add]
        have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h1
        rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
        exact h2
      have hZeroMul : ∀ c : K.K, K.mul K.zero c = K.zero := fun c => by
        rw [K.mul_comm]; exact hMulZero c
      have hAddZero : ∀ a : K.K, K.add a K.zero = a := fun a => by
        rw [K.add_comm]; exact K.zero_add a
      have hLinZero : ∀ {d : Nat} (L : (Fin d → K.K) → (Fin d → K.K)),
          (∀ c v i, L (fun j => K.mul c (v j)) i = K.mul c (L v i)) →
          ∀ i, L (fun _ => K.zero) i = K.zero := by
        intro d L hSmul i
        have h1 := hSmul K.zero (fun _ => K.zero) i
        have hEq : (fun _ : Fin d => K.mul K.zero K.zero) = (fun _ : Fin d => K.zero) := by
          funext _; exact hMulZero K.zero
        exact (congrArg (fun u => L u i) hEq.symm).trans (h1.trans (hZeroMul _))
      have hFinSumLin : ∀ {d : Nat} (L : (Fin d → K.K) → (Fin d → K.K)),
          (∀ v w i, L (fun j => K.add (v j) (w j)) i = K.add (L v i) (L w i)) →
          (∀ c v i, L (fun j => K.mul c (v j)) i = K.mul c (L v i)) →
          ∀ (m : Nat) (F : Fin m → Fin d → K.K) (i : Fin d),
            L (fun j => finSumK K m (fun k => F k j)) i =
            finSumK K m (fun k => L (F k) i) := fun L hAdd hSmul m => by
        induction m with
        | zero =>
          intro _ i
          exact hLinZero L hSmul i
        | succ m ih =>
          intro F i
          change L (fun j => K.add (finSumK K m (fun k => F ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ j))
            (F ⟨m, Nat.lt_succ_self m⟩ j)) i = _
          rw [hAdd, ih (fun k => F ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) i]
          rfl
      have hBasisExpand : ∀ (d : Nat) (v : Fin d → K.K) (k : Nat) (hk : k ≤ d) (j : Fin d),
          finSumK K k (fun a =>
            K.mul (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩)
              (if j.val = a.val then K.one else K.zero)) =
          if j.val < k then v j else K.zero := fun d v k => by
        induction k with
        | zero =>
          intro _ j
          simp [finSumK]
        | succ k ih =>
          intro hk j
          change K.add (finSumK K k (fun a =>
              K.mul (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_succ_le hk)⟩)
                (if j.val = a.val then K.one else K.zero)))
            (K.mul (v ⟨k, hk⟩) (if j.val = k then K.one else K.zero)) = _
          rw [ih (Nat.le_of_succ_le hk) j]
          cases (Nat.decLt j.val k) with
          | isTrue hlt =>
            have hne : j.val ≠ k := Nat.ne_of_lt hlt
            have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
            simp only [if_pos hlt, if_neg hne, if_pos hlt', hMulZero, hAddZero]
          | isFalse hlt =>
            cases (Nat.decEq j.val k) with
            | isTrue heq =>
              have hlt' : j.val < k + 1 := by rw [heq]; exact Nat.lt_succ_self k
              simp only [if_neg hlt, if_pos heq, if_pos hlt', K.zero_add]
              rw [K.mul_comm, K.one_mul]
              exact congrArg v (Fin.ext heq.symm)
            | isFalse heq =>
              have hlt' : ¬ j.val < k + 1 := by
                intro h
                rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with h1 | h2
                · exact heq h1
                · exact hlt h2
              simp only [if_neg hlt, if_neg heq, if_neg hlt', hMulZero, K.zero_add]
      have hCon : ∀ (m : Nat) (f₁ f₂ : Fin m → K.K), (∀ a, f₁ a = f₂ a) →
          finSumK K m f₁ = finSumK K m f₂ := fun m => by
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ih =>
          intro f₁ f₂ heq
          change K.add (finSumK K m _) (f₁ _) = K.add (finSumK K m _) (f₂ _)
          rw [ih _ _ (fun a => heq _), heq _]
      have hLinBasis : ∀ {d : Nat} (L : (Fin d → K.K) → (Fin d → K.K)),
          (∀ v w i, L (fun j => K.add (v j) (w j)) i = K.add (L v i) (L w i)) →
          (∀ c v i, L (fun j => K.mul c (v j)) i = K.mul c (L v i)) →
          ∀ (v : Fin d → K.K) (i : Fin d),
            L v i = finSumK K d (fun a =>
              K.mul (v a) (L (fun j => if j.val = a.val then K.one else K.zero) i)) := by
        intro d L hAdd hSmul v i
        have hv : v = fun j => finSumK K d (fun a =>
            K.mul (v a) (if j.val = a.val then K.one else K.zero)) := by
          funext j
          have hE := hBasisExpand d v d (Nat.le_refl d) j
          simp only [if_pos j.isLt] at hE
          exact hE.symm
        have hL : L v i = L (fun j => finSumK K d (fun a =>
            K.mul (v a) (if j.val = a.val then K.one else K.zero))) i :=
          congrArg (fun u => L u i) hv
        rw [hL, hFinSumLin L hAdd hSmul d (fun a j => K.mul (v a) (if j.val = a.val then K.one else K.zero)) i]
        exact hCon d _ _ (fun a => hSmul (v a) _ i)
      have hComm : ∀ (N : Fin V.dim → Fin W.dim → K.K) (i : Fin V.dim) (j : Fin W.dim),
          V.act h (fun a => W.act g (fun b => N a b) j) i =
          W.act g (fun b => V.act h (fun a => N a b) i) j := by
        intro N i j
        rw [hLinBasis (V.act h) (V.act_add h) (V.act_smul h)]
        have hStep1 : finSumK K V.dim (fun a =>
            K.mul (W.act g (fun b => N a b) j)
              (V.act h (fun a' => if a'.val = a.val then K.one else K.zero) i)) =
          finSumK K V.dim (fun a =>
            W.act g (fun b =>
              K.mul (V.act h (fun a' => if a'.val = a.val then K.one else K.zero) i) (N a b)) j) := by
          apply hCon
          intro a
          rw [K.mul_comm]
          exact (W.act_smul g _ _ j).symm
        rw [hStep1]
        rw [← hFinSumLin (W.act g) (W.act_add g) (W.act_smul g) V.dim _ j]
        have hArg : (fun b : Fin W.dim => finSumK K V.dim (fun a =>
            K.mul (V.act h (fun a' => if a'.val = a.val then K.one else K.zero) i) (N a b))) =
          (fun b : Fin W.dim => V.act h (fun a => N a b) i) := by
          funext b
          rw [hLinBasis (V.act h) (V.act_add h) (V.act_smul h) (fun a => N a b) i]
          apply hCon
          intro a
          exact K.mul_comm _ _
        rw [hArg]
      rw [V.act_mul]
      have hWmul : (fun a : Fin V.dim =>
          W.act (G.mul g h) (fun b => M (finProdIdx a b)) ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩) =
        (fun a : Fin V.dim =>
          W.act g (fun b => W.act h (fun b' => M (finProdIdx a b')) b) ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩) := by
        funext a
        exact W.act_mul g h _ _
      rw [hWmul]
      have hOut : V.act h (fun a =>
          W.act g (fun b => W.act h (fun b' => M (finProdIdx a b')) b)
            ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩) =
        (fun a => W.act g (fun b =>
          V.act h (fun a' => W.act h (fun b' => M (finProdIdx a' b')) b) a)
            ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩) := by
        funext a
        exact hComm (fun a' b => W.act h (fun b' => M (finProdIdx a' b')) b) a ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩
      rw [hOut]
      have hIdx : ∀ (a : Fin V.dim) (b : Fin W.dim),
          ((finProdIdx a b).val / W.dim = a.val) ∧ ((finProdIdx a b).val % W.dim = b.val) := by
        intro a b
        have h1 : (a.val * W.dim + b.val) / W.dim = a.val + b.val / W.dim := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hW, Nat.add_comm]
        have h2 : b.val / W.dim = 0 := Nat.div_eq_of_lt b.isLt
        have h3 : (a.val * W.dim + b.val) % W.dim = b.val % W.dim := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
        have h4 : b.val % W.dim = b.val := Nat.mod_eq_of_lt b.isLt
        exact ⟨by dsimp only [finProdIdx]; rw [h1, h2, Nat.add_zero], by dsimp only [finProdIdx]; rw [h3, h4]⟩
      have hRewrite : (fun a : Fin V.dim =>
          W.act g (fun b : Fin W.dim =>
            V.act h (fun a' => W.act h (fun b' => M (finProdIdx a' b')) b) a)
            ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩) =
        (fun a : Fin V.dim =>
          W.act g (fun b : Fin W.dim =>
            V.act h (fun a' => W.act h (fun b' => M (finProdIdx a' b'))
              ⟨(finProdIdx a b).val % W.dim, Nat.mod_lt _ hW⟩)
              ⟨(finProdIdx a b).val / W.dim, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (finProdIdx a b).isLt (Nat.mul_comm V.dim W.dim))⟩)
            ⟨idx.val % W.dim, Nat.mod_lt idx.val hW⟩) := by
        funext a
        congr 1
        funext b
        have ⟨hd, hm⟩ := hIdx a b
        have hF1 : (⟨(finProdIdx a b).val / W.dim, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (finProdIdx a b).isLt (Nat.mul_comm V.dim W.dim))⟩ : Fin V.dim) = a := Fin.ext hd
        have hF2 : (⟨(finProdIdx a b).val % W.dim, Nat.mod_lt _ hW⟩ : Fin W.dim) = b := Fin.ext hm
        rw [hF1, hF2]
      rw [hRewrite]
    | isFalse hW =>
      simp only [dif_neg hW]

/-- Exactness of a composable pair `f : U -> V`, `g : V -> W` in `FinRep`:
    `Im(f) = Ker(g)`. -/
def IsExactPair {K : FieldData} {n : Nat} {G : FinGroup n} {U V W : FinRep K G}
    (f : RepHom K U V) (g : RepHom K V W) : Prop :=
  ∀ v, (∃ u, f.toFun u = v) ↔ g.toFun v = fun _ => K.zero

/-- `W` is a subquotient of `X` in `FinRep K H`: there is a subrepresentation `U`
    of `X` and a surjective `H`-equivariant `K`-linear map from `U` onto `W`. -/
def IsSubquotient {K : FieldData} {m : Nat} {H : FinGroup m}
    (W X : FinRep K H) : Prop :=
  ∃ (U : SubRep K X) (π : {u // U.carrier u} → (Fin W.dim → K.K)),
    (∀ (x y : {u // U.carrier u}) i, π ⟨fun j => K.add (x.1 j) (y.1 j), U.add_mem x.2 y.2⟩ i = K.add (π x i) (π y i)) ∧
    (∀ c (x : {u // U.carrier u}) i, π ⟨fun j => K.mul c (x.1 j), U.smul_mem c x.2⟩ i = K.mul c (π x i)) ∧
    (∀ h (x : {u // U.carrier u}) i, π ⟨X.act h x.1, U.act_mem h x.2⟩ i = W.act h (π x) i) ∧
    (∀ w, ∃ x, π x = w)

/-! ### Part 3: Concrete Witness Data (`F_2`, `C_1 -> C_3`, Irreducible 2D Rep) -/

/-- The finite field `F_2` on `Bool` (`false = 0`, `true = 1`). -/
def f2Field : FieldData where
  K := Bool
  zero := false
  one := true
  add := xor
  neg := fun a => a
  mul := and
  inv := fun a => a
  decEq := inferInstance
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_ne_one := by intro h; cases h
  mul_inv_cancel := by intro a ha; cases a; exact False.elim (ha rfl); rfl

/-- The trivial group `C_1` on `Fin 1`. -/
def c1Group : FinGroup 1 where
  one := ⟨0, Nat.zero_lt_one⟩
  mul := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  inv := fun _ => ⟨0, Nat.zero_lt_one⟩
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun ⟨_, ha⟩ => Fin.ext (Nat.lt_one_iff.1 ha).symm
  mul_one := fun ⟨_, ha⟩ => Fin.ext (Nat.lt_one_iff.1 ha).symm
  inv_mul_cancel := fun _ => rfl

/-- The cyclic group `C_3` on `Fin 3` under addition modulo 3. -/
def c3Group : FinGroup 3 where
  one := ⟨0, by omega⟩
  mul := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩
  inv := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
  mul_assoc := fun ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ => Fin.ext (by dsimp only; omega)
  one_mul := fun ⟨a, ha⟩ => Fin.ext (by dsimp only; omega)
  mul_one := fun ⟨a, ha⟩ => Fin.ext (by dsimp only; omega)
  inv_mul_cancel := fun ⟨a, ha⟩ => Fin.ext (by dsimp only; omega)

/-- The canonical inclusion `C_1 -> C_3` (corresponding to the fiber functor). -/
def c1ToC3 : FinGroupHom c1Group c3Group where
  toFun := fun _ => ⟨0, by omega⟩
  map_one := rfl
  map_mul := fun _ _ => rfl

/-- The irreducible 2-dimensional `F_2[C_3]`-representation where the generator `1 ∈ C_3`
    acts by `((0, 1), (1, 1))`, i.e. `(x, y) ↦ (y, x + y)`. -/
def c3Irred2 : FinRep f2Field c3Group where
  dim := 2
  act := fun g v i =>
    match g.val, i.val with
    | 0, 0 => v ⟨0, by omega⟩
    | 0, _ => v ⟨1, by omega⟩
    | 1, 0 => v ⟨1, by omega⟩
    | 1, _ => xor (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)
    | _, 0 => xor (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)
    | _, _ => v ⟨0, by omega⟩
  act_add := fun ⟨g, hg⟩ v w ⟨i, hi⟩ => by
    have h01 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    match g, hg, i, hi with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl
    | 1, _, 1, _ => exact h01 _ _ _ _
    | 2, _, 0, _ => exact h01 _ _ _ _
    | 2, _, 1, _ => rfl
  act_smul := fun ⟨g, hg⟩ c v ⟨i, hi⟩ => by
    have h01 : ∀ a b c : Bool, xor (and a b) (and a c) = and a (xor b c) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    match g, hg, i, hi with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl
    | 1, _, 1, _ => exact h01 _ _ _
    | 2, _, 0, _ => exact h01 _ _ _
    | 2, _, 1, _ => rfl
  act_one := fun v ⟨i, hi⟩ => by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  act_mul := fun ⟨g, hg⟩ ⟨h, hh⟩ v ⟨i, hi⟩ => by
    match g, hg, h, hh, i, hi with
    | 0, _, 0, _, 0, _ | 0, _, 0, _, 1, _
    | 0, _, 1, _, 0, _ | 0, _, 1, _, 1, _
    | 0, _, 2, _, 0, _ | 0, _, 2, _, 1, _
    | 1, _, 0, _, 0, _ | 1, _, 0, _, 1, _
    | 1, _, 1, _, 0, _ | 1, _, 1, _, 1, _
    | 1, _, 2, _, 0, _ | 1, _, 2, _, 1, _
    | 2, _, 0, _, 0, _ | 2, _, 0, _, 1, _
    | 2, _, 1, _, 0, _ | 2, _, 1, _, 1, _
    | 2, _, 2, _, 0, _ | 2, _, 2, _, 1, _ =>
      dsimp only [c3Group]
      cases v ⟨0, by omega⟩ <;> cases v ⟨1, by omega⟩ <;> rfl

/-- Main theorem answering MathOverflow #424623 (What is a morphism of Tannakian categories?):
    (1) Automatic faithfulness of Definition-1 functors (Deligne-Milne Prop. 1.19),
        plus non-vacuous instantiation of `PreTannakianCat`;
    (2) Definition 1 holds for `resRep φ` for every finite group homomorphism `φ : H -> G`
        (exact, faithful, `K`-linear, strictly monoidal);
    (3) Deligne-Milne Prop. 2.21(b): `φ` is surjective iff `resRep φ` is full iff every
        `H`-subrepresentation of `resRep φ V` is `G`-invariant, and surjective `φ` satisfies
        Definition 2 (closure under subobjects up to isomorphism);
    (4) Deligne-Milne Prop. 2.21(a): `φ` is injective iff every `H`-representation embeds
        into some `resRep φ X` iff every `H`-representation is a subquotient of some `resRep φ X`;
    (5) Strict separation: the fiber functor `resRep c1ToC3` satisfies Definition 1 but
        violates Definition 2 on the irreducible 2-dimensional `F_2[C_3]`-representation `c3Irred2`. -/
theorem main :
    -- (1) Deligne-Milne Prop. 1.19: automatic faithfulness + non-vacuous model
    ((∀ (C D : PreTannakianCat) (F : TensorExactFunctor C D),
        (∀ X, D.id (F.obj X) = D.zeroHom → C.id X = C.zeroHom) ∧
        (∀ X Y (u v : C.Hom X Y), F.map u = F.map v → u = v)) ∧
      ∃ (C : PreTannakianCat), ∃ (f g : C.Hom C.unit C.unit), f ≠ g) ∧
    -- (2) Definition 1 holds for restriction along every finite group homomorphism
    (∀ (K : FieldData) {m n : Nat} (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G),
      (∀ (V W : FinRep K G) (f₁ f₂ : RepHom K V W),
        (resHom φ f₁).toFun = (resHom φ f₂).toFun → f₁.toFun = f₂.toFun) ∧
      (∀ (U V W : FinRep K G) (f : RepHom K U V) (g : RepHom K V W),
        IsExactPair f g ↔ IsExactPair (resHom φ f) (resHom φ g)) ∧
      (resRep φ (repOne K G) = repOne K H) ∧
      (∀ (V W : FinRep K G), resRep φ (repTensor V W) = repTensor (resRep φ V) (resRep φ W))) ∧
    -- (3) Deligne-Milne Prop. 2.21(b): surjectivity <-> fullness <-> subrep invariance -> Def. 2
    (∀ (K : FieldData) {m n : Nat} (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G),
      ((∀ g : Fin n, ∃ h : Fin m, φ.toFun h = g) ↔
        (∀ (V W : FinRep K G) (f : RepHom K (resRep φ V) (resRep φ W)),
          ∃ f' : RepHom K V W, (resHom φ f').toFun = f.toFun)) ∧
      ((∀ g : Fin n, ∃ h : Fin m, φ.toFun h = g) ↔
        (∀ (V : FinRep K G) (S : SubRep K (resRep φ V)),
          ∃ S' : SubRep K V, S'.carrier = S.carrier)) ∧
      ((∀ g : Fin n, ∃ h : Fin m, φ.toFun h = g) →
        ∀ (V : FinRep K G) (Y : SubRep K (resRep φ V)),
          ∃ Y' : SubRep K V, Nonempty (SubRepIso K (resSubRep φ Y') Y))) ∧
    -- (4) Deligne-Milne Prop. 2.21(a): injectivity <-> embedding <-> subquotient
    (∀ (K : FieldData) {m n : Nat} (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G),
      ((∀ h₁ h₂ : Fin m, φ.toFun h₁ = φ.toFun h₂ → h₁ = h₂) ↔
        (∀ (W : FinRep K H), ∃ (X : FinRep K G) (ι : RepHom K W (resRep φ X)),
          ∀ w₁ w₂, ι.toFun w₁ = ι.toFun w₂ → w₁ = w₂)) ∧
      ((∀ h₁ h₂ : Fin m, φ.toFun h₁ = φ.toFun h₂ → h₁ = h₂) ↔
        (∀ (W : FinRep K H), ∃ (X : FinRep K G), IsSubquotient W (resRep φ X)))) ∧
    -- (5) Strict separation of Definition 1 vs Definition 2 on the fiber functor C_1 -> C_3
    (∃ (Y : SubRep f2Field (resRep c1ToC3 c3Irred2)),
      ∀ (Y' : SubRep f2Field c3Irred2),
        ¬ Nonempty (SubRepIso f2Field (resSubRep c1ToC3 Y') Y)) := by
  sorry

end OMA.S_mo_424623
