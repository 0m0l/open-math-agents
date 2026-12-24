import Mathlib.Init

/-!
# Internal Notion of Flat Continuous Presheaf / Diagram (MO 344061)

In topos theory, the internal form of Diaconescu's theorem (Johnstone,
*Sketches of an Elephant*, B3.2.7) establishes that geometric morphisms
$\mathcal{E} \to \mathcal{S}^{\mathbf{C}^{\mathrm{op}}}$ over a base topos
$\mathcal{S}$ correspond to internally flat diagrams $F : p^*\mathbf{C} \to \mathcal{E}$
(those whose internal category of elements $\int F$ is internally cofiltered).
MO 344061 asks for the corresponding internal notion of *flat continuous*
diagram on an internal site $(\mathbf{C}, J)$ classifying geometric morphisms
$\mathcal{E} \to \mathbf{Sh}_{\mathcal{S}}(\mathbf{C}, J)$.

Working from first principles in Lean 4 (importing only `Mathlib.Init`), we formalize:
1. **Internal Flatness & Left-Exactness of the Diaconescu Tensor Product**:
   For any small/internal category `C` and any internally flat diagram `F` on `C`
   (defined via internal cofilteredness of $\int F$: inhabitedness, spans, and
   equalizers), the tensor-product inverse image functor $P \mapsto P \otimes_{\mathbf{C}} F$
   preserves finite limits (the terminal presheaf, binary products, and equalizers)
   and satisfies the Yoneda evaluation isomorphism $\mathbf{y}(c) \otimes_{\mathbf{C}} F \cong F(c)$.
2. **Automatic Flatness Monomorphism**:
   For any flat diagram `F` and any sieve `R` on `c`, the canonical sieve colimit
   map $R \otimes_{\mathbf{C}} F \to F(c)$ is automatically injective.
3. **Four-Way Characterization of Internal Flat Continuity (Internal Diaconescu for Sites)**:
   For any site `(C, J)` and any internally flat diagram `F` on `C`, the following
   are pairwise equivalent:
   - **(a) Internal $J$-continuity (joint epimorphicity)**: for every covering sieve
     $R \in J(c)$ and every $y \in F(c)$, there exist $f : d \to c$ in $R$ and
     $x \in F(d)$ with $F(f)(x) = y$;
   - **(b) Colimiting cocone**: `F` sends every covering sieve $R \in J(c)$ to a
     colimiting cocone;
   - **(c) Sheaf-localization condition**: the induced inverse image functor
     $(-) \otimes_{\mathbf{C}} F$ inverts every covering sieve inclusion
     $R \hookrightarrow \mathbf{y}(c)$ for $R \in J(c)$;
   - **(d) Bijectivity of the sieve colimit map** $R \otimes_{\mathbf{C}} F \to F(c)$
     for every $R \in J(c)$.
4. **Nontrivial Separation Witness**:
   There exists a site `(C, J)` admitting both an internally flat $J$-continuous
   diagram and an internally flat non-continuous diagram.
-/

namespace OMA.S_mo_344061

/-- An internal (small) category. -/
structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A presheaf (contravariant functor `Cᵒᵖ → Type`) on `C`. -/
structure Presheaf (C : SmallCat) where
  obj : C.Obj → Type 0
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj Y → obj X
  map_id : ∀ {X : C.Obj} (p : obj X), map (C.id X) p = p
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (p : obj Z),
    map (C.comp g f) p = map f (map g p)

/-- A natural transformation between presheaves on `C`. -/
structure PShHom {C : SmallCat} (P Q : Presheaf C) where
  app : ∀ c : C.Obj, P.obj c → Q.obj c
  nat : ∀ {d c : C.Obj} (f : C.Hom d c) (p : P.obj c),
    app d (P.map f p) = Q.map f (app c p)

/-- The terminal presheaf on `C`. -/
def terminalPresheaf (C : SmallCat) : Presheaf C where
  obj := fun _ => PUnit
  map := fun _ _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The binary product of two presheaves on `C`. -/
def prodPresheaf {C : SmallCat} (P Q : Presheaf C) : Presheaf C where
  obj := fun c => P.obj c × Q.obj c
  map := fun f pq => (P.map f pq.1, Q.map f pq.2)
  map_id := fun pq => by cases pq; exact Prod.ext (P.map_id _) (Q.map_id _)
  map_comp := fun g f pq => by cases pq; exact Prod.ext (P.map_comp g f _) (Q.map_comp g f _)

/-- The equalizer presheaf of two parallel presheaf morphisms `α, β : P ⇉ Q`. -/
def eqPresheaf {C : SmallCat} {P Q : Presheaf C}
    (α β : PShHom P Q) : Presheaf C where
  obj := fun c => { p : P.obj c // α.app c p = β.app c p }
  map := fun f p => ⟨P.map f p.1, by rw [α.nat, β.nat, p.2]⟩
  map_id := fun p => Subtype.ext (P.map_id p.1)
  map_comp := fun g f p => Subtype.ext (P.map_comp g f p.1)

/-- The canonical inclusion from the equalizer presheaf into `P`. -/
def eqIncl {C : SmallCat} {P Q : Presheaf C}
    (α β : PShHom P Q) : PShHom (eqPresheaf α β) P where
  app := fun _ p => p.1
  nat := fun _ _ => rfl

/-- The representable presheaf `y(c) = C(-, c)`. -/
def yoneda (C : SmallCat) (c : C.Obj) : Presheaf C where
  obj := fun d => C.Hom d c
  map := fun g f => C.comp f g
  map_id := fun f => C.comp_id f
  map_comp := fun g f h => (C.comp_assoc h g f).symm

/-- A sieve on an object `c` of `C`. -/
structure Sieve (C : SmallCat) (c : C.Obj) where
  mem : ∀ {d : C.Obj}, C.Hom d c → Prop
  closed : ∀ {d e : C.Obj} (f : C.Hom d c) (g : C.Hom e d),
    mem f → mem (C.comp f g)

/-- The maximal sieve on `c`. -/
def maxSieve (C : SmallCat) (c : C.Obj) : Sieve C c where
  mem := fun _ => True
  closed := fun _ _ _ => trivial

/-- The pullback of a sieve `R` on `c` along `g : d → c`. -/
def pullbackSieve {C : SmallCat} {c d : C.Obj} (R : Sieve C c) (g : C.Hom d c) :
    Sieve C d where
  mem := fun f => R.mem (C.comp g f)
  closed := fun f h hf => by
    rw [← C.comp_assoc]
    exact R.closed (C.comp g f) h hf

/-- A sieve `R` on `c` viewed as a sub-presheaf of `y(c)`. -/
def sievePresheaf {C : SmallCat} {c : C.Obj} (R : Sieve C c) : Presheaf C where
  obj := fun d => { f : C.Hom d c // R.mem f }
  map := fun g f => ⟨C.comp f.1 g, R.closed f.1 g f.2⟩
  map_id := fun f => Subtype.ext (C.comp_id f.1)
  map_comp := fun g f h => Subtype.ext (C.comp_assoc h.1 g f).symm

/-- The canonical sub-presheaf inclusion `R ↪ y(c)`. -/
def sieveIncl {C : SmallCat} {c : C.Obj} (R : Sieve C c) :
    PShHom (sievePresheaf R) (yoneda C c) where
  app := fun _ f => f.1
  nat := fun _ _ => rfl

/-- An internal Grothendieck topology on `C`. -/
structure GrothendieckTopology (C : SmallCat) where
  covers : ∀ c : C.Obj, Sieve C c → Prop
  max_cover : ∀ c : C.Obj, covers c (maxSieve C c)
  pullback_stable : ∀ {c d : C.Obj} (R : Sieve C c) (g : C.Hom d c),
    covers c R → covers d (pullbackSieve R g)
  transitive : ∀ {c : C.Obj} (R S : Sieve C c),
    covers c R →
    (∀ {d : C.Obj} (f : C.Hom d c), R.mem f → covers d (pullbackSieve S f)) →
    covers c S

/-- An internal covariant diagram `F : C → Type` (i.e., an internal presheaf on `Cᵒᵖ`). -/
structure Diagram (C : SmallCat) where
  obj : C.Obj → Type 0
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj X → obj Y
  map_id : ∀ {X : C.Obj} (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (x : obj X),
    map (C.comp g f) x = map g (map f x)

/-- Internal flatness of a diagram `F` on `C`: its internal category of elements
    $\int_{\mathbf{C}} F$ is internally cofiltered (inhabited, spans, equalizers). -/
structure IsFlat {C : SmallCat} (F : Diagram C) : Prop where
  inhabited : ∃ (c : C.Obj) (_ : F.obj c), True
  span : ∀ {c₁ c₂ : C.Obj} (x₁ : F.obj c₁) (x₂ : F.obj c₂),
    ∃ (d : C.Obj) (z : F.obj d) (f₁ : C.Hom d c₁) (f₂ : C.Hom d c₂),
      F.map f₁ z = x₁ ∧ F.map f₂ z = x₂
  equalizer : ∀ {c₁ c₂ : C.Obj} (x : F.obj c₁) (f g : C.Hom c₁ c₂),
    F.map f x = F.map g x →
    ∃ (d : C.Obj) (z : F.obj d) (h : C.Hom d c₁),
      F.map h z = x ∧ C.comp f h = C.comp g h

/-- Internal $J$-continuity of a diagram `F` on a site `(C, J)`: for every covering
    sieve $R \in J(c)$, the family $\{F(f) : F(d) \to F(c) \mid (d, f) \in R\}$ is
    jointly epimorphic. -/
def IsContinuous {C : SmallCat} (J : GrothendieckTopology C) (F : Diagram C) : Prop :=
  ∀ (c : C.Obj) (R : Sieve C c), J.covers c R →
    ∀ y : F.obj c, ∃ (d : C.Obj) (f : C.Hom d c), R.mem f ∧ ∃ x : F.obj d, F.map f x = y

/-- Generating relation for the Diaconescu tensor product `P ⊗_C F`. -/
inductive TensorStep {C : SmallCat} (P : Presheaf C) (F : Diagram C) :
    (Σ c : C.Obj, P.obj c × F.obj c) → (Σ c : C.Obj, P.obj c × F.obj c) → Prop
  | mk {d c : C.Obj} (f : C.Hom d c) (p : P.obj c) (x : F.obj d) :
      TensorStep P F ⟨d, (P.map f p, x)⟩ ⟨c, (p, F.map f x)⟩

/-- The Diaconescu tensor product (coend) `P ⊗_C F`. -/
def Tensor {C : SmallCat} (P : Presheaf C) (F : Diagram C) : Type 0 :=
  Quot (TensorStep P F)

/-- Functorial action of `(-) ⊗_C F` on presheaf morphisms. -/
def tensorMap {C : SmallCat} {P Q : Presheaf C} (α : PShHom P Q) (F : Diagram C) :
    Tensor P F → Tensor Q F :=
  Quot.lift
    (fun a => Quot.mk (TensorStep Q F) ⟨a.1, (α.app a.1 a.2.1, a.2.2)⟩)
    (fun _ _ h => by
      cases h with
      | mk f p x =>
        rw [α.nat f p]
        exact Quot.sound (TensorStep.mk f (α.app _ p) x))

/-- Canonical evaluation `y(c) ⊗_C F → F(c)`, `⟦⟨d, (f, x)⟩⟧ ↦ F(f)(x)`. -/
def yonedaEval {C : SmallCat} (c : C.Obj) (F : Diagram C) :
    Tensor (yoneda C c) F → F.obj c :=
  Quot.lift
    (fun a => F.map a.2.1 a.2.2)
    (fun _ _ h => by
      cases h with
      | mk f p x =>
        exact F.map_comp p f x)

/-- Canonical sieve colimit map `R ⊗_C F → F(c)`, `⟦⟨d, (f, x)⟩⟧ ↦ F(f)(x)`. -/
def sieveColimMap {C : SmallCat} {c : C.Obj} (R : Sieve C c) (F : Diagram C) :
    Tensor (sievePresheaf R) F → F.obj c :=
  fun q => yonedaEval c F (tensorMap (sieveIncl R) F q)

/-- Canonical product comparison `(P × Q) ⊗_C F → (P ⊗_C F) × (Q ⊗_C F)`. -/
def prodComparison {C : SmallCat} (P Q : Presheaf C) (F : Diagram C) :
    Tensor (prodPresheaf P Q) F → Tensor P F × Tensor Q F :=
  Quot.lift
    (fun a => (Quot.mk (TensorStep P F) ⟨a.1, (a.2.1.1, a.2.2)⟩,
               Quot.mk (TensorStep Q F) ⟨a.1, (a.2.1.2, a.2.2)⟩))
    (fun _ _ h => by
      cases h with
      | mk f pq x =>
        exact Prod.ext
          (Quot.sound (TensorStep.mk f pq.1 x))
          (Quot.sound (TensorStep.mk f pq.2 x)))

/-- A function `f : A → B` is injective. -/
def IsInjective {A B : Type 0} (f : A → B) : Prop :=
  ∀ x y : A, f x = f y → x = y

/-- A function `f : A → B` is bijective (both injective and surjective). -/
def IsBijective {A B : Type 0} (f : A → B) : Prop :=
  IsInjective f ∧ ∀ b : B, ∃ a : A, f a = b

/-- `F` sends the sieve `R` on `c` to a colimiting cocone: every compatible family
    of maps `φ_f : F(d) → Z` (`f ∈ R`) factors uniquely through `F(c)`. -/
def IsColimitingOverSieve {C : SmallCat} {c : C.Obj}
    (R : Sieve C c) (F : Diagram C) : Prop :=
  ∀ (Z : Type 0) (φ : ∀ {d : C.Obj} (f : C.Hom d c), R.mem f → F.obj d → Z),
    (∀ {d e : C.Obj} (f : C.Hom d c) (hf : R.mem f) (g : C.Hom e d) (x : F.obj e),
      φ (C.comp f g) (R.closed f g hf) x = φ f hf (F.map g x)) →
    ∃ ψ : F.obj c → Z,
      (∀ {d : C.Obj} (f : C.Hom d c) (hf : R.mem f) (x : F.obj d),
        ψ (F.map f x) = φ f hf x) ∧
      ∀ ψ' : F.obj c → Z,
        (∀ {d : C.Obj} (f : C.Hom d c) (hf : R.mem f) (x : F.obj d),
          ψ' (F.map f x) = φ f hf x) →
        ψ' = ψ

/--
**Main Theorem (MO 344061 — Internal Flat Continuous Presheaves & Diaconescu's Theorem for Sites)**

1. **Yoneda Evaluation & Left-Exactness of `(-) ⊗_C F` for Flat `F`**:
   For every small/internal category `C` and every internally flat diagram `F` on `C`:
   - `yonedaEval c F : y(c) ⊗_C F → F(c)` is bijective for every `c`;
   - `1 ⊗_C F` is a singleton (preserves terminal object);
   - `prodComparison P Q F : (P × Q) ⊗_C F → (P ⊗_C F) × (Q ⊗_C F)` is bijective
     (preserves binary products);
   - `tensorMap (eqIncl α β) F` is an equalizer of `tensorMap α F` and `tensorMap β F`
     (injective, with image exactly `{ q | tensorMap α F q = tensorMap β F q }`).
2. **Automatic Flatness Monomorphism**:
   For every flat diagram `F` and every sieve `R` on `c`, `sieveColimMap R F` is injective.
3. **Four-Way Characterization of Internal Flat Continuity**:
   For every site `(C, J)` and every internally flat diagram `F` on `C`, the following
   four conditions are pairwise equivalent:
   - `IsContinuous J F` (joint epimorphicity on covering sieves),
   - `∀ c R, J.covers c R → IsColimitingOverSieve R F`,
   - `∀ c R, J.covers c R → IsBijective (tensorMap (sieveIncl R) F)`,
   - `∀ c R, J.covers c R → IsBijective (sieveColimMap R F)`.
4. **Nontrivial Separation Witness**:
   There exists a site `(C, J)` and two internally flat diagrams `F₁, F₂` on `C` such
   that `IsContinuous J F₁` holds while `¬ IsContinuous J F₂`.
-/
theorem main :
    (∀ (C : SmallCat) (F : Diagram C), IsFlat F →
      (∀ c : C.Obj, IsBijective (yonedaEval c F)) ∧
      (∃ u : Tensor (terminalPresheaf C) F, ∀ v : Tensor (terminalPresheaf C) F, v = u) ∧
      (∀ P Q : Presheaf C, IsBijective (prodComparison P Q F)) ∧
      (∀ (P Q : Presheaf C) (α β : PShHom P Q),
        IsInjective (tensorMap (eqIncl α β) F) ∧
        ∀ q : Tensor P F,
          tensorMap α F q = tensorMap β F q ↔
          ∃ r : Tensor (eqPresheaf α β) F, tensorMap (eqIncl α β) F r = q)) ∧
    (∀ (C : SmallCat) (F : Diagram C), IsFlat F →
      ∀ (c : C.Obj) (R : Sieve C c), IsInjective (sieveColimMap R F)) ∧
    (∀ (C : SmallCat) (J : GrothendieckTopology C) (F : Diagram C), IsFlat F →
      (IsContinuous J F ↔
        ∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsColimitingOverSieve R F) ∧
      (IsContinuous J F ↔
        ∀ (c : C.Obj) (R : Sieve C c), J.covers c R →
          IsBijective (tensorMap (sieveIncl R) F)) ∧
      (IsContinuous J F ↔
        ∀ (c : C.Obj) (R : Sieve C c), J.covers c R →
          IsBijective (sieveColimMap R F))) ∧
    (∃ (C : SmallCat) (J : GrothendieckTopology C) (F₁ F₂ : Diagram C),
      IsFlat F₁ ∧ IsContinuous J F₁ ∧ IsFlat F₂ ∧ ¬ IsContinuous J F₂) := by
  sorry

end OMA.S_mo_344061
