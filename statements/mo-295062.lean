import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_295062

/-!
# Symmetric Monoidal $K$-Theory vs. Exact-Sequence $K$-Theory (`mo-295062`)

Formalization of Grayson's comparison theorem between symmetric monoidal
$K$-theory ($\Omega B(\iota C)$) and exact-sequence $K$-theory ($\Omega S_\bullet C$)
when every short exact sequence in a Quillen exact category $C$ splits, together
with the direct upper-triangular unipotent decomposition of $\iota S_2(C)$ over
$B_2(\iota C)$:

1. **Exact Categories & Split Exactness**: `ExactCat` (additive category with
   biproducts `⊕`, zero `0`, and a class `IsExact` of admissible short exact
   sequences containing all split sequences) and `AllExactSplit C`.
2. **$K_0^{\oplus}(C) \xrightarrow{\sim} K_0^{\mathrm{ex}}(C)$**: Canonical
   surjective group homomorphism `compK0 C : K0Monoidal C → K0Exact C`, which is
   a bijection whenever `AllExactSplit C` holds.
3. **Direct Simplicial Level-2 Comparison (`B₂(ιC) → ιS₂(C)`)**:
   - Canonical split-sequence functor `Φ₂ : B₂(ιC) → ιS₂(C)` and retraction
     `R₂ : ιS₂(C) → B₂(ιC)` with `R₂ ∘ Φ₂ = id`.
   - The fiber of `R₂` over `(id_A, id_D)` is canonically isomorphic as a group
     to `(Hom(D, A), +, 0)` via strictly upper-triangular shears
     `h ↦ id_{A⊕D} + inl ∘ h ∘ snd`.
   - Unique semidirect factorization of every automorphism in `ιS₂(C)` into a
     block-diagonal automorphism followed by a strictly upper-triangular shear.
   - Essential surjectivity of `Φ₂` whenever `AllExactSplit C` holds.
4. **Non-Degenerate Positive Witness (`f2VecCat`)**: finite-dimensional
   $\mathbb{F}_2$-vector spaces satisfy `AllExactSplit`, have non-degenerate
   $K_0^{\oplus} \cong K_0^{\mathrm{ex}}$, and exhibit a genuinely nontrivial
   upper-triangular shear automorphism at `(1, 1)`.
5. **Non-Degenerate Negative Witness (`z4ModCat`)**: finitely generated
   $\mathbb{Z}/4\mathbb{Z}$-modules $(\mathbb{Z}/2\mathbb{Z})^a \oplus (\mathbb{Z}/4\mathbb{Z})^b$
   fail `AllExactSplit` via $0 \to \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$,
   causing `compK0` to fail injectivity (`[ℤ/4ℤ] ≠ [ℤ/2ℤ ⊕ ℤ/2ℤ]` in $K_0^{\oplus}$
   while equal in $K_0^{\mathrm{ex}}$).
-/

/-! ## Part 1: Additive Exact Categories and Split Exact Sequences -/

/-- An additive category equipped with binary biproducts and a class of
admissible short exact sequences (Quillen exact category structure). -/
structure ExactCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ A, Hom A A
  comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)
  -- Additive structure on Hom sets
  zeroHom : ∀ A B, Hom A B
  add : ∀ {A B}, Hom A B → Hom A B → Hom A B
  neg : ∀ {A B}, Hom A B → Hom A B
  add_assoc : ∀ {A B} (f g h : Hom A B), add (add f g) h = add f (add g h)
  add_comm : ∀ {A B} (f g : Hom A B), add f g = add g f
  zero_add : ∀ {A B} (f : Hom A B), add (zeroHom A B) f = f
  add_left_neg : ∀ {A B} (f : Hom A B), add (neg f) f = zeroHom A B
  comp_zero : ∀ {A B C} (f : Hom A B), comp (zeroHom B C) f = zeroHom A C
  zero_comp : ∀ {A B C} (g : Hom B C), comp g (zeroHom A B) = zeroHom A C
  comp_add : ∀ {A B C} (g : Hom B C) (f₁ f₂ : Hom A B),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {A B C} (g₁ g₂ : Hom B C) (f : Hom A B),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  -- Zero object and binary biproducts
  zeroObj : Obj
  zeroObj_id : id zeroObj = zeroHom zeroObj zeroObj
  biproduct : Obj → Obj → Obj
  inl : ∀ A B, Hom A (biproduct A B)
  inr : ∀ A B, Hom B (biproduct A B)
  fst : ∀ A B, Hom (biproduct A B) A
  snd : ∀ A B, Hom (biproduct A B) B
  fst_inl : ∀ A B, comp (fst A B) (inl A B) = id A
  snd_inr : ∀ A B, comp (snd A B) (inr A B) = id B
  fst_inr : ∀ A B, comp (fst A B) (inr A B) = zeroHom B A
  snd_inl : ∀ A B, comp (snd A B) (inl A B) = zeroHom A B
  biproduct_id : ∀ A B,
    add (comp (inl A B) (fst A B)) (comp (inr A B) (snd A B)) = id (biproduct A B)
  -- Admissible short exact sequences
  IsExact : ∀ {A B D}, Hom A B → Hom B D → Prop
  exact_comp_zero : ∀ {A B D} {i : Hom A B} {p : Hom B D},
    IsExact i p → comp p i = zeroHom A D
  exact_split : ∀ A D, IsExact (inl A D) (snd A D)

/-- An isomorphism in an exact category `C`. -/
structure Iso (C : ExactCat) (A B : C.Obj) where
  hom : C.Hom A B
  inv : C.Hom B A
  hom_inv : C.comp hom inv = C.id B
  inv_hom : C.comp inv hom = C.id A

/-- Identity isomorphism. -/
def Iso.refl (C : ExactCat) (A : C.Obj) : Iso C A A where
  hom := C.id A
  inv := C.id A
  hom_inv := C.id_comp (C.id A)
  inv_hom := C.id_comp (C.id A)

/-- Inverse isomorphism. -/
def Iso.symm {C : ExactCat} {A B : C.Obj} (e : Iso C A B) : Iso C B A where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

/-- Composition of isomorphisms. -/
def Iso.trans {C : ExactCat} {A B D : C.Obj} (e₁ : Iso C A B) (e₂ : Iso C B D) :
    Iso C A D where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]

/-- A short exact sequence `A → B → D` splits iff it admits a biproduct splitting `(r, s)`. -/
def IsSplitExact (C : ExactCat) {A B D : C.Obj} (i : C.Hom A B) (p : C.Hom B D) : Prop :=
  ∃ (r : C.Hom B A) (s : C.Hom D B),
    C.comp r i = C.id A ∧
    C.comp p s = C.id D ∧
    C.comp r s = C.zeroHom D A ∧
    C.add (C.comp i r) (C.comp s p) = C.id B

/-- Every admissible short exact sequence in `C` splits. -/
def AllExactSplit (C : ExactCat) : Prop :=
  ∀ {A B D : C.Obj} (i : C.Hom A B) (p : C.Hom B D),
    C.IsExact i p → IsSplitExact C i p

/-! ## Part 2: Symmetric Monoidal $K_0^{\oplus}(C)$ vs. Exact-Sequence $K_0^{\mathrm{ex}}(C)$ -/

/-- Equivalence relation generating the symmetric monoidal Grothendieck group `K0Monoidal C`. -/
inductive MonoidalRel (C : ExactCat) : (C.Obj × C.Obj) → (C.Obj × C.Obj) → Prop
  | refl (x) : MonoidalRel C x x
  | symm {x y} : MonoidalRel C x y → MonoidalRel C y x
  | trans {x y z} : MonoidalRel C x y → MonoidalRel C y z → MonoidalRel C x z
  | iso {A A' B B'} : Nonempty (Iso C A A') → Nonempty (Iso C B B') →
      MonoidalRel C (A, B) (A', B')
  | cancel (A B E) :
      MonoidalRel C (C.biproduct A E, C.biproduct B E) (A, B)
  | add_cong {A₁ B₁ A₂ B₂ C₁ D₁ C₂ D₂} :
      MonoidalRel C (A₁, B₁) (A₂, B₂) →
      MonoidalRel C (C₁, D₁) (C₂, D₂) →
      MonoidalRel C (C.biproduct A₁ C₁, C.biproduct B₁ D₁)
                    (C.biproduct A₂ C₂, C.biproduct B₂ D₂)

/-- Symmetric monoidal $K_0^{\oplus}(C) = \pi_0(\Omega B(\iota C))$. -/
def K0Monoidal (C : ExactCat) : Type :=
  Quot (MonoidalRel C)

/-- Canonical quotient map into `K0Monoidal C`. -/
def k0MonMk (C : ExactCat) (p : C.Obj × C.Obj) : K0Monoidal C :=
  Quot.mk (MonoidalRel C) p

/-- Zero element of `K0Monoidal C`. -/
def k0MonZero (C : ExactCat) : K0Monoidal C :=
  k0MonMk C (C.zeroObj, C.zeroObj)

/-- Addition on `K0Monoidal C`. -/
def k0MonAdd (C : ExactCat) : K0Monoidal C → K0Monoidal C → K0Monoidal C :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => k0MonMk C (C.biproduct p.1 q.1, C.biproduct p.2 q.2))
      (fun _ _ hq => Quot.sound (MonoidalRel.add_cong (MonoidalRel.refl p) hq)))
    (fun _ _ hp => by
      funext y
      refine Quot.inductionOn y fun q => ?_
      exact Quot.sound (MonoidalRel.add_cong hp (MonoidalRel.refl q)))

/-- Equivalence relation generating the exact-sequence Grothendieck group `K0Exact C`. -/
inductive ExactRel (C : ExactCat) : (C.Obj × C.Obj) → (C.Obj × C.Obj) → Prop
  | refl (x) : ExactRel C x x
  | symm {x y} : ExactRel C x y → ExactRel C y x
  | trans {x y z} : ExactRel C x y → ExactRel C y z → ExactRel C x z
  | iso {A A' B B'} : Nonempty (Iso C A A') → Nonempty (Iso C B B') →
      ExactRel C (A, B) (A', B')
  | cancel (A B E) :
      ExactRel C (C.biproduct A E, C.biproduct B E) (A, B)
  | add_cong {A₁ B₁ A₂ B₂ C₁ D₁ C₂ D₂} :
      ExactRel C (A₁, B₁) (A₂, B₂) →
      ExactRel C (C₁, D₁) (C₂, D₂) →
      ExactRel C (C.biproduct A₁ C₁, C.biproduct B₁ D₁)
                 (C.biproduct A₂ C₂, C.biproduct B₂ D₂)
  | exact {A B D} (i : C.Hom A B) (p : C.Hom B D) :
      C.IsExact i p →
      ExactRel C (B, C.zeroObj) (C.biproduct A D, C.zeroObj)

/-- Exact-sequence $K_0^{\mathrm{ex}}(C) = \pi_0(\Omega S_\bullet C)$. -/
def K0Exact (C : ExactCat) : Type :=
  Quot (ExactRel C)

/-- Canonical quotient map into `K0Exact C`. -/
def k0ExMk (C : ExactCat) (p : C.Obj × C.Obj) : K0Exact C :=
  Quot.mk (ExactRel C) p

/-- Zero element of `K0Exact C`. -/
def k0ExZero (C : ExactCat) : K0Exact C :=
  k0ExMk C (C.zeroObj, C.zeroObj)

/-- Addition on `K0Exact C`. -/
def k0ExAdd (C : ExactCat) : K0Exact C → K0Exact C → K0Exact C :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => k0ExMk C (C.biproduct p.1 q.1, C.biproduct p.2 q.2))
      (fun _ _ hq => Quot.sound (ExactRel.add_cong (ExactRel.refl p) hq)))
    (fun _ _ hp => by
      funext y
      refine Quot.inductionOn y fun q => ?_
      exact Quot.sound (ExactRel.add_cong hp (ExactRel.refl q)))

/-- Canonical comparison map `K0Monoidal C → K0Exact C`. -/
def compK0 (C : ExactCat) : K0Monoidal C → K0Exact C :=
  Quot.lift (k0ExMk C) (fun _ _ h => by
    apply Quot.sound
    induction h with
    | refl x => exact ExactRel.refl x
    | symm _ ih => exact ExactRel.symm ih
    | trans _ _ ih1 ih2 => exact ExactRel.trans ih1 ih2
    | iso h1 h2 => exact ExactRel.iso h1 h2
    | cancel A B E => exact ExactRel.cancel A B E
    | add_cong _ _ ih1 ih2 => exact ExactRel.add_cong ih1 ih2)

/-! ## Part 3: Level-2 Comparison `B₂(ιC) → ιS₂(C)` & Upper-Triangular Shears -/

/-- Morphisms in the level-2 bar groupoid `B₂(ιC)` (pairs of isomorphisms). -/
structure B2Iso (C : ExactCat) (p q : C.Obj × C.Obj) where
  fstIso : Iso C p.1 q.1
  sndIso : Iso C p.2 q.2

/-- Identity morphism in `B₂(ιC)`. -/
def B2Iso.id (C : ExactCat) (p : C.Obj × C.Obj) : B2Iso C p p where
  fstIso := Iso.refl C p.1
  sndIso := Iso.refl C p.2

/-- Objects of the level-2 Waldhausen groupoid `ιS₂(C)` (admissible short exact sequences). -/
structure S2Obj (C : ExactCat) where
  A : C.Obj
  B : C.Obj
  D : C.Obj
  i : C.Hom A B
  p : C.Hom B D
  exact : C.IsExact i p

/-- Morphisms in `ιS₂(C)` (isomorphisms of admissible short exact sequences). -/
structure S2Iso (C : ExactCat) (E F : S2Obj C) where
  isoA : Iso C E.A F.A
  isoB : Iso C E.B F.B
  isoD : Iso C E.D F.D
  comm_left : C.comp isoB.hom E.i = C.comp F.i isoA.hom
  comm_right : C.comp F.p isoB.hom = C.comp isoD.hom E.p

/-- Identity morphism in `ιS₂(C)`. -/
def S2Iso.id (C : ExactCat) (E : S2Obj C) : S2Iso C E E where
  isoA := Iso.refl C E.A
  isoB := Iso.refl C E.B
  isoD := Iso.refl C E.D
  comm_left := (C.id_comp E.i).trans (C.comp_id E.i).symm
  comm_right := (C.comp_id E.p).trans (C.id_comp E.p).symm

/-- Composition of morphisms in `ιS₂(C)`. -/
def S2Iso.comp (C : ExactCat) {E F G : S2Obj C} (v : S2Iso C F G) (u : S2Iso C E F) :
    S2Iso C E G where
  isoA := Iso.trans u.isoA v.isoA
  isoB := Iso.trans u.isoB v.isoB
  isoD := Iso.trans u.isoD v.isoD
  comm_left := by
    change C.comp (C.comp v.isoB.hom u.isoB.hom) E.i = C.comp G.i (C.comp v.isoA.hom u.isoA.hom)
    rw [C.comp_assoc, u.comm_left, ← C.comp_assoc, v.comm_left, C.comp_assoc]
  comm_right := by
    change C.comp G.p (C.comp v.isoB.hom u.isoB.hom) = C.comp (C.comp v.isoD.hom u.isoD.hom) E.p
    rw [← C.comp_assoc, v.comm_right, C.comp_assoc, u.comm_right, ← C.comp_assoc]

/-- Block-diagonal morphism `α ⊕ γ : A ⊕ D → A' ⊕ D'`. -/
def biproductMap (C : ExactCat) {A A' D D' : C.Obj}
    (α : C.Hom A A') (γ : C.Hom D D') : C.Hom (C.biproduct A D) (C.biproduct A' D') :=
  C.add (C.comp (C.inl A' D') (C.comp α (C.fst A D)))
        (C.comp (C.inr A' D') (C.comp γ (C.snd A D)))

/-- Canonical split-sequence functor `Φ₂ : B₂(ιC) → ιS₂(C)` on objects. -/
def phi2Obj (C : ExactCat) (A D : C.Obj) : S2Obj C where
  A := A
  B := C.biproduct A D
  D := D
  i := C.inl A D
  p := C.snd A D
  exact := C.exact_split A D

/-- Canonical split-sequence functor `Φ₂ : B₂(ιC) → ιS₂(C)` on isomorphisms (block-diagonal). -/
def phi2Iso (C : ExactCat) {p q : C.Obj × C.Obj} (u : B2Iso C p q) :
    S2Iso C (phi2Obj C p.1 p.2) (phi2Obj C q.1 q.2) where
  isoA := u.fstIso
  isoB :=
    { hom := biproductMap C u.fstIso.hom u.sndIso.hom
      inv := biproductMap C u.fstIso.inv u.sndIso.inv
      hom_inv := by
        dsimp only [phi2Obj, biproductMap]
        rw [C.add_comp, C.comp_add, C.comp_add]
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (C.fst p.1 p.2) (C.inl p.1 p.2), C.fst_inl, C.id_comp]
        rw [← C.comp_assoc (C.fst p.1 p.2) (C.inr p.1 p.2), C.fst_inr, C.comp_zero, C.zero_comp, C.zero_comp]
        rw [← C.comp_assoc (C.snd p.1 p.2) (C.inl p.1 p.2), C.snd_inl, C.comp_zero, C.zero_comp, C.zero_comp]
        rw [← C.comp_assoc (C.snd p.1 p.2) (C.inr p.1 p.2), C.snd_inr, C.id_comp]
        rw [C.add_comm _ (C.zeroHom _ _), C.zero_add, C.zero_add]
        rw [← C.comp_assoc u.fstIso.hom, u.fstIso.hom_inv, C.id_comp]
        rw [← C.comp_assoc u.sndIso.hom, u.sndIso.hom_inv, C.id_comp]
        exact C.biproduct_id q.1 q.2
      inv_hom := by
        dsimp only [phi2Obj, biproductMap]
        rw [C.add_comp, C.comp_add, C.comp_add]
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (C.fst q.1 q.2) (C.inl q.1 q.2), C.fst_inl, C.id_comp]
        rw [← C.comp_assoc (C.fst q.1 q.2) (C.inr q.1 q.2), C.fst_inr, C.comp_zero, C.zero_comp, C.zero_comp]
        rw [← C.comp_assoc (C.snd q.1 q.2) (C.inl q.1 q.2), C.snd_inl, C.comp_zero, C.zero_comp, C.zero_comp]
        rw [← C.comp_assoc (C.snd q.1 q.2) (C.inr q.1 q.2), C.snd_inr, C.id_comp]
        rw [C.add_comm _ (C.zeroHom _ _), C.zero_add, C.zero_add]
        rw [← C.comp_assoc u.fstIso.inv, u.fstIso.inv_hom, C.id_comp]
        rw [← C.comp_assoc u.sndIso.inv, u.sndIso.inv_hom, C.id_comp]
        exact C.biproduct_id p.1 p.2 }
  isoD := u.sndIso
  comm_left := by
    dsimp only [phi2Obj, biproductMap]
    rw [C.add_comp, C.comp_assoc, C.comp_assoc, C.fst_inl, C.comp_id,
        C.comp_assoc, C.comp_assoc, C.snd_inl, C.zero_comp, C.zero_comp,
        C.add_comm, C.zero_add]
  comm_right := by
    dsimp only [phi2Obj, biproductMap]
    rw [C.comp_add, ← C.comp_assoc, C.snd_inl, C.comp_zero, C.zero_add,
        ← C.comp_assoc, C.snd_inr, C.id_comp]

/-- Canonical retraction functor `R₂ : ιS₂(C) → B₂(ιC)` on objects. -/
def retract2Obj (C : ExactCat) (E : S2Obj C) : C.Obj × C.Obj :=
  (E.A, E.D)

/-- Canonical retraction functor `R₂ : ιS₂(C) → B₂(ιC)` on isomorphisms. -/
def retract2Iso (C : ExactCat) {E F : S2Obj C} (u : S2Iso C E F) :
    B2Iso C (retract2Obj C E) (retract2Obj C F) where
  fstIso := u.isoA
  sndIso := u.isoD

/-- Strictly upper-triangular unipotent shear automorphism `id_{A⊕D} + inl ∘ h ∘ snd`
associated to `h : Hom(D, A)` in `Aut_{ιS₂(C)}(Φ₂(A, D))`. -/
def shearIso (C : ExactCat) (A D : C.Obj) (h : C.Hom D A) :
    S2Iso C (phi2Obj C A D) (phi2Obj C A D) where
  isoA := Iso.refl C A
  isoB :=
    { hom := C.add (C.id (C.biproduct A D)) (C.comp (C.inl A D) (C.comp h (C.snd A D)))
      inv := C.add (C.id (C.biproduct A D)) (C.comp (C.inl A D) (C.comp (C.neg h) (C.snd A D)))
      hom_inv := by
        dsimp only [phi2Obj]
        rw [C.add_comp, C.comp_add, C.comp_add, C.id_comp, C.comp_id, C.id_comp]
        have hnil : C.comp (C.comp (C.inl A D) (C.comp h (C.snd A D)))
            (C.comp (C.inl A D) (C.comp (C.neg h) (C.snd A D))) =
            C.zeroHom (C.biproduct A D) (C.biproduct A D) := by
          rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.snd A D), C.snd_inl,
              C.comp_zero, C.zero_comp, C.zero_comp]
        rw [hnil, C.add_comm _ (C.zeroHom _ _), C.zero_add, C.add_assoc]
        have hcancel :
            C.add (C.comp (C.inl A D) (C.comp (C.neg h) (C.snd A D)))
                  (C.comp (C.inl A D) (C.comp h (C.snd A D))) =
            C.zeroHom (C.biproduct A D) (C.biproduct A D) := by
          rw [← C.comp_add, ← C.add_comp, C.add_left_neg, C.comp_zero, C.zero_comp]
        rw [hcancel, C.add_comm, C.zero_add]
      inv_hom := by
        dsimp only [phi2Obj]
        rw [C.add_comp, C.comp_add, C.comp_add, C.id_comp, C.comp_id, C.id_comp]
        have hnil : C.comp (C.comp (C.inl A D) (C.comp (C.neg h) (C.snd A D)))
            (C.comp (C.inl A D) (C.comp h (C.snd A D))) =
            C.zeroHom (C.biproduct A D) (C.biproduct A D) := by
          rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.snd A D), C.snd_inl,
              C.comp_zero, C.zero_comp, C.zero_comp]
        rw [hnil, C.add_comm _ (C.zeroHom _ _), C.zero_add, C.add_assoc]
        have hcancel :
            C.add (C.comp (C.inl A D) (C.comp h (C.snd A D)))
                  (C.comp (C.inl A D) (C.comp (C.neg h) (C.snd A D))) =
            C.zeroHom (C.biproduct A D) (C.biproduct A D) := by
          rw [C.add_comm, ← C.comp_add, ← C.add_comp, C.add_left_neg, C.comp_zero, C.zero_comp]
        rw [hcancel, C.add_comm, C.zero_add] }
  isoD := Iso.refl C D
  comm_left := by
    dsimp only [phi2Obj, Iso.refl]
    rw [C.add_comp, C.id_comp, C.comp_assoc, C.comp_assoc, C.snd_inl, C.zero_comp,
        C.zero_comp, C.add_comm, C.zero_add, C.comp_id]
  comm_right := by
    dsimp only [phi2Obj, Iso.refl]
    rw [C.comp_add, C.comp_id, ← C.comp_assoc, C.snd_inl, C.comp_zero,
        C.add_comm, C.zero_add, C.id_comp]

/-! ## Part 4: Concrete Positive (`f2VecCat`) and Negative (`z4ModCat`) Witnesses -/

/-- Additive maps between `𝔽₂`-vector spaces `Fin n → Bool`. -/
structure F2Lin (n m : Nat) where
  toFun : (Fin n → Bool) → (Fin m → Bool)
  map_zero : toFun (fun _ => false) = (fun _ => false)
  map_add : ∀ x y, toFun (fun i => xor (x i) (y i)) = fun j => xor (toFun x j) (toFun y j)

/-- Positive witness: the split exact category of finite-dimensional `𝔽₂`-vector spaces. -/
def f2VecCat : ExactCat where
  Obj := Nat
  Hom := F2Lin
  id n :=
    { toFun := fun x => x
      map_zero := rfl
      map_add := fun _ _ => rfl }
  comp g f :=
    { toFun := fun x => g.toFun (f.toFun x)
      map_zero := by rw [f.map_zero, g.map_zero]
      map_add := fun x y => by rw [f.map_add, g.map_add] }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  zeroHom _ _ :=
    { toFun := fun _ _ => false
      map_zero := rfl
      map_add := fun _ _ => rfl }
  add f g :=
    { toFun := fun x j => xor (f.toFun x j) (g.toFun x j)
      map_zero := by funext j; rw [f.map_zero, g.map_zero]; rfl
      map_add := fun x y => by
        funext j
        rw [f.map_add, g.map_add]
        dsimp only
        cases f.toFun x j <;> cases f.toFun y j <;> cases g.toFun x j <;> cases g.toFun y j <;> rfl }
  neg f := f
  add_assoc f g h := by
    cases f; cases g; cases h
    congr; funext x j; exact Bool.xor_assoc _ _ _
  add_comm f g := by
    cases f; cases g
    congr; funext x j; exact Bool.xor_comm _ _
  zero_add f := by
    cases f; congr; funext x j; exact Bool.false_xor _
  add_left_neg f := by
    cases f; congr; funext x j; exact Bool.xor_self _
  comp_zero _ := rfl
  zero_comp g := by
    cases g with
    | mk toFun map_zero map_add =>
      congr; funext x; exact map_zero
  comp_add g f₁ f₂ := by
    cases g with
    | mk toFun map_zero map_add =>
      congr; funext x; exact map_add (f₁.toFun x) (f₂.toFun x)
  add_comp _ _ _ := rfl
  zeroObj := 0
  zeroObj_id := by
    congr; funext x j; exact Fin.elim0 j
  biproduct n m := n + m
  inl n m :=
    { toFun := fun x k => if h : k.1 < n then x ⟨k.1, h⟩ else false
      map_zero := by funext k; split <;> rfl
      map_add := fun x y => by funext k; split <;> rfl }
  inr n m :=
    { toFun := fun y k => if h : k.1 < n then false else y ⟨k.1 - n, by omega⟩
      map_zero := by funext k; split <;> rfl
      map_add := fun x y => by funext k; split <;> rfl }
  fst n m :=
    { toFun := fun z i => z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n m)⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  snd n m :=
    { toFun := fun z j => z ⟨n + j.1, Nat.add_lt_add_left j.2 n⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  fst_inl n m := by
    congr; funext x i; simp [i.2]
  snd_inr n m := by
    congr; funext y j
    dsimp only
    have hnot : ¬ (n + j.1 < n) := by omega
    simp [hnot]
  fst_inr n m := by
    congr; funext y i; simp [i.2]
  snd_inl n m := by
    congr; funext x j
    dsimp only
    have hnot : ¬ (n + j.1 < n) := by omega
    simp [hnot]
  biproduct_id n m := by
    congr; funext z k
    dsimp only
    by_cases hk : k.1 < n
    · simp [hk]
    · simp [hk]
      have heq : (⟨n + (k.1 - n), by omega⟩ : Fin (n + m)) = k :=
        Fin.ext (show n + (k.1 - n) = k.1 by omega)
      rw [heq]
  IsExact {A B D} i p :=
    ∃ (r : F2Lin B A) (s : F2Lin D B),
      (∀ x, r.toFun (i.toFun x) = x) ∧
      (∀ y, p.toFun (s.toFun y) = y) ∧
      (∀ y, r.toFun (s.toFun y) = fun _ => false) ∧
      (∀ z j, xor (i.toFun (r.toFun z) j) (s.toFun (p.toFun z) j) = z j)
  exact_comp_zero {A B D} {i p} h := by
    rcases h with ⟨r, s, hri, hps, _, hsum⟩
    congr
    funext x
    have h1 := hsum (i.toFun x)
    have h2 : s.toFun (p.toFun (i.toFun x)) = fun _ => false := by
      funext j
      have hj := h1 j
      rw [hri x] at hj
      cases hx : i.toFun x j <;> cases hy : s.toFun (p.toFun (i.toFun x)) j <;>
        simp [hx, hy] at hj ⊢
    calc
      p.toFun (i.toFun x) = p.toFun (s.toFun (p.toFun (i.toFun x))) := (hps _).symm
      _ = p.toFun (fun _ => false) := congrArg p.toFun h2
      _ = fun _ => false := p.map_zero
  exact_split A D :=
    ⟨{ toFun := fun z i => z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right A D)⟩
       map_zero := rfl
       map_add := fun _ _ => rfl },
     { toFun := fun y k => if h : k.1 < A then false else y ⟨k.1 - A, by omega⟩
       map_zero := by funext k; split <;> rfl
       map_add := fun x y => by funext k; split <;> rfl },
     fun x => by funext i; dsimp only; simp [i.2],
     fun y => by funext j; dsimp only; rw [dif_neg (by omega)]; exact congrArg y (Fin.ext (Nat.add_sub_cancel_left A j.1)),
     fun y => by funext i; dsimp only; simp [i.2],
     fun z k => by
       dsimp only
       by_cases hk : k.1 < A
       · simp [hk]
       · simp [hk]
         have heq : (⟨A + (k.1 - A), by omega⟩ : Fin (A + D)) = k :=
           Fin.ext (show A + (k.1 - A) = k.1 by omega)
         rw [heq]⟩

/-- Distinguished objects in `f2VecCat`. -/
def f2Zero : f2VecCat.Obj := (0 : Nat)
def f2One : f2VecCat.Obj := (1 : Nat)

/-- Underlying carrier of the `ℤ/4ℤ`-module `(ℤ/2ℤ)^a ⊕ (ℤ/4ℤ)^b`. -/
def Z4Carrier (p : Nat × Nat) : Type :=
  (Fin p.1 → Fin 2) × (Fin p.2 → Fin 4)

/-- Zero element of `Z4Carrier p`. -/
def z4Zero (p : Nat × Nat) : Z4Carrier p :=
  (fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)

/-- Pointwise addition in `Z4Carrier p`. -/
def z4Add {p : Nat × Nat} (x y : Z4Carrier p) : Z4Carrier p :=
  (fun i => ⟨((x.1 i).1 + (y.1 i).1) % 2, Nat.mod_lt _ (by decide)⟩,
   fun j => ⟨((x.2 j).1 + (y.2 j).1) % 4, Nat.mod_lt _ (by decide)⟩)

/-- Pointwise negation in `Z4Carrier p`. -/
def z4Neg {p : Nat × Nat} (x : Z4Carrier p) : Z4Carrier p :=
  (fun i => ⟨(2 - (x.1 i).1) % 2, Nat.mod_lt _ (by decide)⟩,
   fun j => ⟨(4 - (x.2 j).1) % 4, Nat.mod_lt _ (by decide)⟩)

/-- Homomorphisms of `ℤ/4ℤ`-modules between `Z4Carrier p` and `Z4Carrier q`. -/
structure Z4Hom (p q : Nat × Nat) where
  toFun : Z4Carrier p → Z4Carrier q
  map_zero : toFun (z4Zero p) = z4Zero q
  map_add : ∀ x y, toFun (z4Add x y) = z4Add (toFun x) (toFun y)

/-- Negative witness: finitely generated `ℤ/4ℤ`-modules `(ℤ/2ℤ)^a ⊕ (ℤ/4ℤ)^b`
with genuine kernel-cokernel short exact sequences. -/
def z4ModCat : ExactCat where
  Obj := Nat × Nat
  Hom := Z4Hom
  id p :=
    { toFun := fun x => x
      map_zero := rfl
      map_add := fun _ _ => rfl }
  comp g f :=
    { toFun := fun x => g.toFun (f.toFun x)
      map_zero := by rw [f.map_zero, g.map_zero]
      map_add := fun x y => by rw [f.map_add, g.map_add] }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  zeroHom _ q :=
    { toFun := fun _ => z4Zero q
      map_zero := rfl
      map_add := fun _ _ => rfl }
  add f g :=
    { toFun := fun x => z4Add (f.toFun x) (g.toFun x)
      map_zero := by rw [f.map_zero, g.map_zero]; rfl
      map_add := fun x y => by
        rw [f.map_add, g.map_add]
        apply Prod.ext
        · funext i; apply Fin.ext; dsimp [z4Add]; omega
        · funext j; apply Fin.ext; dsimp [z4Add]; omega }
  neg f :=
    { toFun := fun x => z4Neg (f.toFun x)
      map_zero := by
        rw [f.map_zero]
        apply Prod.ext <;> (funext _; apply Fin.ext; dsimp [z4Neg, z4Zero])
      map_add := fun x y => by
        rw [f.map_add]
        apply Prod.ext
        · funext i; apply Fin.ext; dsimp [z4Add, z4Neg]
          have h1 := ((f.toFun x).1 i).2
          have h2 := ((f.toFun y).1 i).2
          omega
        · funext j; apply Fin.ext; dsimp [z4Add, z4Neg]
          have h1 := ((f.toFun x).2 j).2
          have h2 := ((f.toFun y).2 j).2
          omega }
  add_assoc f g h := by
    cases f; cases g; cases h
    congr; funext x
    apply Prod.ext
    · funext i; apply Fin.ext; dsimp [z4Add]; omega
    · funext j; apply Fin.ext; dsimp [z4Add]; omega
  add_comm f g := by
    cases f; cases g
    congr; funext x
    apply Prod.ext
    · funext i; apply Fin.ext; dsimp [z4Add]; omega
    · funext j; apply Fin.ext; dsimp [z4Add]; omega
  zero_add f := by
    cases f; congr; funext x
    apply Prod.ext
    · funext i; apply Fin.ext; dsimp [z4Add, z4Zero]; omega
    · funext j; apply Fin.ext; dsimp [z4Add, z4Zero]; omega
  add_left_neg f := by
    cases f with
    | mk toFun _ _ =>
      congr; funext x
      apply Prod.ext
      · funext i; apply Fin.ext; dsimp [z4Add, z4Neg, z4Zero]
        have h1 := ((toFun x).1 i).2
        omega
      · funext j; apply Fin.ext; dsimp [z4Add, z4Neg, z4Zero]
        have h1 := ((toFun x).2 j).2
        omega
  comp_zero _ := rfl
  zero_comp g := by
    cases g with
    | mk toFun map_zero map_add =>
      congr; funext x; exact map_zero
  comp_add g f₁ f₂ := by
    cases g with
    | mk toFun map_zero map_add =>
      congr; funext x; exact map_add (f₁.toFun x) (f₂.toFun x)
  add_comp _ _ _ := rfl
  zeroObj := (0, 0)
  zeroObj_id := by
    congr; funext x
    apply Prod.ext
    · funext i; exact Fin.elim0 i
    · funext j; exact Fin.elim0 j
  biproduct p q := (p.1 + q.1, p.2 + q.2)
  inl p q :=
    { toFun := fun x =>
        (fun i => if h : i.1 < p.1 then x.1 ⟨i.1, h⟩ else ⟨0, by decide⟩,
         fun j => if h : j.1 < p.2 then x.2 ⟨j.1, h⟩ else ⟨0, by decide⟩)
      map_zero := by
        apply Prod.ext
        · funext i; dsimp [z4Zero]; split <;> rfl
        · funext j; dsimp [z4Zero]; split <;> rfl
      map_add := fun x y => by
        apply Prod.ext
        · funext i; dsimp [z4Add]; split <;> rfl
        · funext j; dsimp [z4Add]; split <;> rfl }
  inr p q :=
    { toFun := fun y =>
        (fun i => if h : i.1 < p.1 then ⟨0, by decide⟩ else y.1 ⟨i.1 - p.1, by omega⟩,
         fun j => if h : j.1 < p.2 then ⟨0, by decide⟩ else y.2 ⟨j.1 - p.2, by omega⟩)
      map_zero := by
        apply Prod.ext
        · funext i; dsimp [z4Zero]; split <;> rfl
        · funext j; dsimp [z4Zero]; split <;> rfl
      map_add := fun x y => by
        apply Prod.ext
        · funext i; dsimp [z4Add]; split <;> rfl
        · funext j; dsimp [z4Add]; split <;> rfl }
  fst p q :=
    { toFun := fun z =>
        (fun i => z.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p.1 q.1)⟩,
         fun j => z.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p.2 q.2)⟩)
      map_zero := rfl
      map_add := fun _ _ => rfl }
  snd p q :=
    { toFun := fun z =>
        (fun i => z.1 ⟨p.1 + i.1, Nat.add_lt_add_left i.2 p.1⟩,
         fun j => z.2 ⟨p.2 + j.1, Nat.add_lt_add_left j.2 p.2⟩)
      map_zero := rfl
      map_add := fun _ _ => rfl }
  fst_inl p q := by
    congr; funext x
    apply Prod.ext
    · funext i; dsimp only; simp [i.2]
    · funext j; dsimp only; simp [j.2]
  snd_inr p q := by
    congr; funext y
    apply Prod.ext
    · funext i; dsimp only; rw [dif_neg (by omega)]; exact congrArg y.1 (Fin.ext (Nat.add_sub_cancel_left p.1 i.1))
    · funext j; dsimp only; rw [dif_neg (by omega)]; exact congrArg y.2 (Fin.ext (Nat.add_sub_cancel_left p.2 j.1))
  fst_inr p q := by
    congr; funext y
    apply Prod.ext
    · funext i; dsimp only; simp [i.2, z4Zero]
    · funext j; dsimp only; simp [j.2, z4Zero]
  snd_inl p q := by
    congr; funext x
    apply Prod.ext
    · funext i; dsimp only; rw [dif_neg (by omega)]; rfl
    · funext j; dsimp only; rw [dif_neg (by omega)]; rfl
  biproduct_id p q := by
    congr; funext z
    apply Prod.ext
    · funext i
      dsimp only [z4Add]
      by_cases hi : i.1 < p.1
      · apply Fin.ext; simp [hi]
      · apply Fin.ext; simp [hi]
        have heq : (⟨p.1 + (i.1 - p.1), by omega⟩ : Fin (p.1 + q.1)) = i :=
          Fin.ext (show p.1 + (i.1 - p.1) = i.1 by omega)
        rw [heq]; omega
    · funext j
      dsimp only [z4Add]
      by_cases hj : j.1 < p.2
      · apply Fin.ext; simp [hj]
      · apply Fin.ext; simp [hj]
        have heq : (⟨p.2 + (j.1 - p.2), by omega⟩ : Fin (p.2 + q.2)) = j :=
          Fin.ext (show p.2 + (j.1 - p.2) = j.1 by omega)
        rw [heq]; omega
  IsExact {A B D} i p :=
    (∀ x, p.toFun (i.toFun x) = z4Zero D) ∧
    (∀ x₁ x₂, i.toFun x₁ = i.toFun x₂ → x₁ = x₂) ∧
    (∀ y, ∃ z, p.toFun z = y) ∧
    (∀ z, p.toFun z = z4Zero D → ∃ x, i.toFun x = z)
  exact_comp_zero {A B D} {i p} h := by
    congr; funext x; exact h.1 x
  exact_split p q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      apply Prod.ext
      · funext i; dsimp only; rw [dif_neg (by omega)]; rfl
      · funext j; dsimp only; rw [dif_neg (by omega)]; rfl
    · intro x₁ x₂ hx
      apply Prod.ext
      · funext i
        have hi := congrFun (congrArg Prod.fst hx)
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p.1 q.1)⟩
        simpa [i.2] using hi
      · funext j
        have hj := congrFun (congrArg Prod.snd hx)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p.2 q.2)⟩
        simpa [j.2] using hj
    · intro y
      refine ⟨(fun i => if h : i.1 < p.1 then ⟨0, by decide⟩ else y.1 ⟨i.1 - p.1, by omega⟩,
               fun j => if h : j.1 < p.2 then ⟨0, by decide⟩ else y.2 ⟨j.1 - p.2, by omega⟩), ?_⟩
      apply Prod.ext
      · funext i; dsimp only; rw [dif_neg (by omega)]; exact congrArg y.1 (Fin.ext (Nat.add_sub_cancel_left p.1 i.1))
      · funext j; dsimp only; rw [dif_neg (by omega)]; exact congrArg y.2 (Fin.ext (Nat.add_sub_cancel_left p.2 j.1))
    · intro z hz
      refine ⟨(fun i => z.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right p.1 q.1)⟩,
               fun j => z.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right p.2 q.2)⟩), ?_⟩
      apply Prod.ext
      · funext i
        dsimp only
        by_cases hi : i.1 < p.1
        · simp [hi]
        · simp [hi]
          have hzi := congrFun (congrArg Prod.fst hz) ⟨i.1 - p.1, by omega⟩
          dsimp only at hzi
          have heq : (⟨p.1 + (i.1 - p.1), by omega⟩ : Fin (p.1 + q.1)) = i :=
            Fin.ext (show p.1 + (i.1 - p.1) = i.1 by omega)
          rw [heq] at hzi
          exact hzi.symm
      · funext j
        dsimp only
        by_cases hj : j.1 < p.2
        · simp [hj]
        · simp [hj]
          have hzj := congrFun (congrArg Prod.snd hz) ⟨j.1 - p.2, by omega⟩
          dsimp only at hzj
          have heq : (⟨p.2 + (j.1 - p.2), by omega⟩ : Fin (p.2 + q.2)) = j :=
            Fin.ext (show p.2 + (j.1 - p.2) = j.1 by omega)
          rw [heq] at hzj
          exact hzj.symm

/-- Distinguished objects in `z4ModCat`: `0`, `ℤ/4ℤ`, and `ℤ/2ℤ ⊕ ℤ/2ℤ`. -/
def z4ZeroObj : z4ModCat.Obj := ((0, 0) : Nat × Nat)
def z4C4 : z4ModCat.Obj := ((0, 1) : Nat × Nat)
def z4C2C2 : z4ModCat.Obj := ((2, 0) : Nat × Nat)

/-! ## Part 5: Main Theorem -/

/--
**Direct Comparison of Symmetric Monoidal and Exact-Sequence $K$-Theory (`mo-295062`)**:
1. **Grothendieck Group Comparison ($K_0^{\oplus} \to K_0^{\mathrm{ex}}$)**:
   For every exact category `C`, `compK0 C : K0Monoidal C → K0Exact C` is a
   surjective additive homomorphism (`compK0 0 = 0`, `compK0 (x + y) = compK0 x + compK0 y`);
   and whenever `AllExactSplit C` holds, `compK0 C` is a bijection.
2. **Direct Level-2 Comparison (`B₂(ιC) → ιS₂(C)`) & Upper-Triangular Unipotent Fiber**:
   For every exact category `C`:
   - `R₂ ∘ Φ₂ = id` on objects and isomorphisms;
   - For any `A, D : C.Obj`, the strictly upper-triangular shear map
     `h ↦ shearIso C A D h` is a group isomorphism from `(Hom(D, A), +, 0)` onto
     the fiber `{ u : Aut_{ιS₂(C)}(Φ₂(A, D)) // R₂(u) = id }`, and every
     automorphism `u` of `Φ₂(A, D)` factors uniquely as
     `shearIso C A D h ∘ Φ₂(R₂(u))`;
   - Whenever `AllExactSplit C` holds, `Φ₂` is essentially surjective.
3. **Non-Degenerate Positive Witness (`f2VecCat`)**:
   `AllExactSplit f2VecCat` holds, `K0Monoidal f2VecCat` is non-degenerate
   (`[1] ≠ [0]`), `compK0 f2VecCat` is bijective, and the upper-triangular shear
   fiber at `(1, 1)` is genuinely nontrivial (`∃ h, shearIso ≠ id`).
4. **Non-Degenerate Negative Witness (`z4ModCat`)**:
   `¬ AllExactSplit z4ModCat`, and `compK0 z4ModCat` is not injective
   (`[ℤ/4ℤ] ≠ [ℤ/2ℤ ⊕ ℤ/2ℤ]` in `K0Monoidal z4ModCat`, yet they have the same
   image in `K0Exact z4ModCat` via `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`).
-/
theorem main :
    (∀ (C : ExactCat),
      compK0 C (k0MonZero C) = k0ExZero C ∧
      (∀ x y, compK0 C (k0MonAdd C x y) = k0ExAdd C (compK0 C x) (compK0 C y)) ∧
      Function.Surjective (compK0 C) ∧
      (AllExactSplit C → Function.Bijective (compK0 C))) ∧
    (∀ (C : ExactCat),
      (∀ A D, retract2Obj C (phi2Obj C A D) = (A, D)) ∧
      (∀ {p q} (u : B2Iso C p q), retract2Iso C (phi2Iso C u) = u) ∧
      (∀ A D,
        (∀ h, retract2Iso C (shearIso C A D h) = B2Iso.id C (A, D)) ∧
        shearIso C A D (C.zeroHom D A) = S2Iso.id C (phi2Obj C A D) ∧
        (∀ h₁ h₂,
          shearIso C A D (C.add h₁ h₂) =
            S2Iso.comp C (shearIso C A D h₁) (shearIso C A D h₂)) ∧
        (∀ (u : S2Iso C (phi2Obj C A D) (phi2Obj C A D)),
          ∃! h : C.Hom D A,
            u = S2Iso.comp C (shearIso C A D h) (phi2Iso C (retract2Iso C u)))) ∧
      (AllExactSplit C →
        ∀ E : S2Obj C, Nonempty (S2Iso C (phi2Obj C E.A E.D) E))) ∧
    (AllExactSplit f2VecCat ∧
      k0MonMk f2VecCat (f2One, f2Zero) ≠ k0MonMk f2VecCat (f2Zero, f2Zero) ∧
      Function.Bijective (compK0 f2VecCat) ∧
      ∃ h : f2VecCat.Hom f2One f2One,
        shearIso f2VecCat f2One f2One h ≠
          S2Iso.id f2VecCat (phi2Obj f2VecCat f2One f2One)) ∧
    (¬ AllExactSplit z4ModCat ∧
      k0MonMk z4ModCat (z4C4, z4ZeroObj) ≠ k0MonMk z4ModCat (z4C2C2, z4ZeroObj) ∧
      compK0 z4ModCat (k0MonMk z4ModCat (z4C4, z4ZeroObj)) =
        compK0 z4ModCat (k0MonMk z4ModCat (z4C2C2, z4ZeroObj))) := by
  sorry

end OMA.S_mo_295062
