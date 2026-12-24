import Mathlib

/-!
# Regular monomorphisms, regular epimorphisms, and universally regular epimorphisms of smooth
premanifolds and smooth manifolds

Source: https://mathoverflow.net/questions/259652

A smooth premanifold is a topological space equipped with its sheaf of smooth real-valued
functions, locally isomorphic to open subsets of Euclidean spaces `ℝ^n` equipped with their
sheaves of `C^∞` functions (with no Hausdorff or paracompactness/second-countability assumptions).
Because every ring homomorphism `ℝ → ℝ` is the identity, morphisms of locally ringed spaces
between smooth premanifolds correspond bijectively to continuous maps whose pullback preserves
the sheaf of smooth functions (`SmoothHom`).

Following the standard convention, a smooth manifold is a Hausdorff, second-countable (hence
paracompact) smooth premanifold (`IsSmoothManifold`).

We resolve the MathOverflow question as follows:
1. Under the pullback-existence definition (`IsStrongUnivRegEpiIn`), the universally regular
   epimorphisms in the category of smooth premanifolds are precisely the surjective submersions.
2. The same exact characterization holds in the category of smooth manifolds.
3. Under the weak definition (`IsWeakUnivRegEpiIn`, requiring only that existing pullbacks are
   regular epimorphisms), universally regular epimorphisms strictly exceed surjective submersions
   in both categories (witnessed by the split epimorphism `(x, y) ↦ x * y^2 : ℝ² → ℝ`).
4. Regular monomorphisms do change between premanifolds and manifolds: every regular monomorphism
   in `Man` has closed image, whereas every open smooth embedding is a regular monomorphism in
   `PreMan` (witnessed by `(0, 1) ↪ ℝ`).
5. In both `PreMan` and `Man`, every regular epimorphism is surjective, every surjective
   submersion is a regular epimorphism, and not every regular epimorphism is a submersion.
-/

namespace OMA.S_mo_259652

/-- A smooth premanifold: a topological space equipped with its sheaf of smooth real-valued
functions, locally isomorphic to open subsets of Euclidean spaces `Fin n → ℝ` with `C^∞`
functions. No Hausdorff, paracompactness, or second-countability assumption is imposed. -/
structure SmoothPremanifold where
  carrier : Type
  top : TopologicalSpace carrier
  /-- `SmoothFun U f` means `f` is smooth on the open set `U`. -/
  SmoothFun : Set carrier → (carrier → ℝ) → Prop
  /-- Smoothness on an open set depends only on the values on that set. -/
  smoothFun_congr : ∀ {U : Set carrier} {f g : carrier → ℝ},
    IsOpen U → (∀ x ∈ U, f x = g x) → SmoothFun U f → SmoothFun U g
  /-- Presheaf restriction property for smooth functions. -/
  smoothFun_mono : ∀ {U V : Set carrier} {f : carrier → ℝ},
    IsOpen U → IsOpen V → V ⊆ U → SmoothFun U f → SmoothFun V f
  /-- Sheaf gluing / locality property for smooth functions. -/
  smoothFun_of_local : ∀ {U : Set carrier} {f : carrier → ℝ}, IsOpen U →
    (∀ x ∈ U, ∃ V : Set carrier, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SmoothFun V f) → SmoothFun U f
  /-- Local isomorphism to an open subset of Euclidean space with its sheaf of `C^∞` functions. -/
  localChart : ∀ x : carrier,
    ∃ (n : ℕ) (e : @OpenPartialHomeomorph carrier (Fin n → ℝ) top inferInstance),
      x ∈ e.source ∧
      ∀ (W : Set carrier), IsOpen W → W ⊆ e.source → ∀ g : carrier → ℝ,
        SmoothFun W g ↔ ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ e.symm) (e.symm ⁻¹' W ∩ e.target)

instance instTopologicalSpaceCarrier (M : SmoothPremanifold) :
    TopologicalSpace M.carrier := M.top

/-- A local smooth chart on a smooth premanifold `M` into `Fin n → ℝ`. -/
def IsChart (M : SmoothPremanifold) {n : ℕ}
    (e : OpenPartialHomeomorph M.carrier (Fin n → ℝ)) : Prop :=
  ∀ (W : Set M.carrier), IsOpen W → W ⊆ e.source → ∀ g : M.carrier → ℝ,
    M.SmoothFun W g ↔ ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ e.symm) (e.symm ⁻¹' W ∩ e.target)

/-- A smooth manifold: a Hausdorff, second-countable (hence paracompact) smooth premanifold. -/
def IsSmoothManifold (M : SmoothPremanifold) : Prop :=
  T2Space M.carrier ∧ SecondCountableTopology M.carrier

/-- A morphism of smooth premanifolds: a continuous map whose pullback preserves the sheaf
of smooth functions. -/
structure SmoothHom (M N : SmoothPremanifold) where
  toFun : M.carrier → N.carrier
  continuous_toFun : Continuous toFun
  smooth_comp : ∀ {V : Set N.carrier} {g : N.carrier → ℝ},
    IsOpen V → N.SmoothFun V g → M.SmoothFun (toFun ⁻¹' V) (g ∘ toFun)

/-- Identity morphism of a smooth premanifold. -/
def SmoothHom.id (M : SmoothPremanifold) : SmoothHom M M where
  toFun := _root_.id
  continuous_toFun := continuous_id
  smooth_comp _ h := h

/-- Composition of morphisms of smooth premanifolds. -/
def SmoothHom.comp {L M N : SmoothPremanifold}
    (g : SmoothHom M N) (f : SmoothHom L M) : SmoothHom L N where
  toFun := g.toFun ∘ f.toFun
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun
  smooth_comp hV h := f.smooth_comp (hV.preimage g.continuous_toFun) (g.smooth_comp hV h)

/-- `f : A → M` is an equalizer of `g₁, g₂ : M ⇉ Z` in the full subcategory determined by `P`. -/
def IsEqualizerIn (P : SmoothPremanifold → Prop) {A M Z : SmoothPremanifold}
    (f : SmoothHom A M) (g₁ g₂ : SmoothHom M Z) : Prop :=
  g₁.comp f = g₂.comp f ∧
  ∀ (T : SmoothPremanifold), P T → ∀ (h : SmoothHom T M),
    g₁.comp h = g₂.comp h → ∃! u : SmoothHom T A, f.comp u = h

/-- `f : A → M` is a regular monomorphism in the full subcategory determined by `P`. -/
def IsRegularMonoIn (P : SmoothPremanifold → Prop) {A M : SmoothPremanifold}
    (f : SmoothHom A M) : Prop :=
  ∃ (Z : SmoothPremanifold), P Z ∧ ∃ (g₁ g₂ : SmoothHom M Z), IsEqualizerIn P f g₁ g₂

/-- `f : M → N` is a coequalizer of `a, b : R ⇉ M` in the full subcategory determined by `P`. -/
def IsCoequalizerIn (P : SmoothPremanifold → Prop) {R M N : SmoothPremanifold}
    (f : SmoothHom M N) (a b : SmoothHom R M) : Prop :=
  f.comp a = f.comp b ∧
  ∀ (Z : SmoothPremanifold), P Z → ∀ (h : SmoothHom M Z),
    h.comp a = h.comp b → ∃! u : SmoothHom N Z, u.comp f = h

/-- `f : M → N` is a regular epimorphism in the full subcategory determined by `P`. -/
def IsRegularEpiIn (P : SmoothPremanifold → Prop) {M N : SmoothPremanifold}
    (f : SmoothHom M N) : Prop :=
  ∃ (R : SmoothPremanifold), P R ∧ ∃ (a b : SmoothHom R M), IsCoequalizerIn P f a b

/-- `(Q, pB, pM)` is a pullback of `f : M → N` along `g : B → N` in the full subcategory `P`. -/
def IsPullbackIn (P : SmoothPremanifold → Prop) {Q B M N : SmoothPremanifold}
    (pB : SmoothHom Q B) (pM : SmoothHom Q M)
    (g : SmoothHom B N) (f : SmoothHom M N) : Prop :=
  g.comp pB = f.comp pM ∧
  ∀ (T : SmoothPremanifold), P T →
    ∀ (hB : SmoothHom T B) (hM : SmoothHom T M),
      g.comp hB = f.comp hM →
      ∃! u : SmoothHom T Q, pB.comp u = hB ∧ pM.comp u = hM

/-- `f : M → N` is a strong universally regular epimorphism in `P`: every pullback of `f`
exists in `P` and its pullback projection is a regular epimorphism in `P`. -/
def IsStrongUnivRegEpiIn (P : SmoothPremanifold → Prop) {M N : SmoothPremanifold}
    (f : SmoothHom M N) : Prop :=
  ∀ (B : SmoothPremanifold), P B → ∀ (g : SmoothHom B N),
    ∃ (Q : SmoothPremanifold), P Q ∧
      ∃ (pB : SmoothHom Q B) (pM : SmoothHom Q M),
        IsPullbackIn P pB pM g f ∧ IsRegularEpiIn P pB

/-- `f : M → N` is a weak universally regular epimorphism in `P`: every existing pullback of `f`
in `P` has pullback projection a regular epimorphism in `P`. -/
def IsWeakUnivRegEpiIn (P : SmoothPremanifold → Prop) {M N : SmoothPremanifold}
    (f : SmoothHom M N) : Prop :=
  ∀ (B Q : SmoothPremanifold), P B → P Q →
    ∀ (g : SmoothHom B N) (pB : SmoothHom Q B) (pM : SmoothHom Q M),
      IsPullbackIn P pB pM g f → IsRegularEpiIn P pB

/-- `f : M → N` is a smooth submersion: at every point `x ∈ M`, its coordinate representation
in local charts has surjective Fréchet derivative. -/
def IsSubmersion {M N : SmoothPremanifold} (f : SmoothHom M N) : Prop :=
  ∀ x : M.carrier,
    ∃ (m n : ℕ)
      (eM : OpenPartialHomeomorph M.carrier (Fin m → ℝ))
      (eN : OpenPartialHomeomorph N.carrier (Fin n → ℝ)),
      IsChart M eM ∧ IsChart N eN ∧ x ∈ eM.source ∧ f.toFun x ∈ eN.source ∧
      Function.Surjective (fderiv ℝ (eN ∘ f.toFun ∘ eM.symm) (eM x))

/-- `f : M → N` is a surjective smooth submersion. -/
def IsSurjectiveSubmersion {M N : SmoothPremanifold} (f : SmoothHom M N) : Prop :=
  Function.Surjective f.toFun ∧ IsSubmersion f

/-- `f : A → M` is an open smooth embedding: a topological open embedding inducing the
smooth structure of `M` on open subsets of `A`. -/
def IsOpenSmoothEmbedding {A M : SmoothPremanifold} (f : SmoothHom A M) : Prop :=
  Topology.IsOpenEmbedding f.toFun ∧
  ∀ (U : Set A.carrier) (g : M.carrier → ℝ), IsOpen U →
    A.SmoothFun U (g ∘ f.toFun) → M.SmoothFun (f.toFun '' U) g

/-- Resolution of MathOverflow 259652 on universally regular epimorphisms, regular monomorphisms,
regular epimorphisms, and the comparison between smooth premanifolds (`PreMan`) and smooth
manifolds (`Man`). -/
theorem main :
    (∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
      IsStrongUnivRegEpiIn (fun _ => True) f ↔ IsSurjectiveSubmersion f) ∧
    (∀ (M N : SmoothPremanifold), IsSmoothManifold M → IsSmoothManifold N →
      ∀ (f : SmoothHom M N),
        IsStrongUnivRegEpiIn IsSmoothManifold f ↔ IsSurjectiveSubmersion f) ∧
    (∃ (M N : SmoothPremanifold) (f : SmoothHom M N),
      IsSmoothManifold M ∧ IsSmoothManifold N ∧
      IsWeakUnivRegEpiIn (fun _ => True) f ∧
      IsWeakUnivRegEpiIn IsSmoothManifold f ∧
      ¬ IsSubmersion f) ∧
    ((∀ (A M : SmoothPremanifold) (f : SmoothHom A M),
        IsSmoothManifold A → IsSmoothManifold M →
        IsRegularMonoIn IsSmoothManifold f → IsClosed (Set.range f.toFun)) ∧
     (∀ (A M : SmoothPremanifold) (f : SmoothHom A M),
        IsOpenSmoothEmbedding f → IsRegularMonoIn (fun _ => True) f) ∧
     (∃ (A M : SmoothPremanifold) (f : SmoothHom A M),
        IsSmoothManifold A ∧ IsSmoothManifold M ∧
        IsRegularMonoIn (fun _ => True) f ∧ ¬ IsRegularMonoIn IsSmoothManifold f)) ∧
    ((∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsRegularEpiIn (fun _ => True) f → Function.Surjective f.toFun) ∧
     (∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsSmoothManifold M → IsSmoothManifold N →
        IsRegularEpiIn IsSmoothManifold f → Function.Surjective f.toFun) ∧
     (∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsSurjectiveSubmersion f → IsRegularEpiIn (fun _ => True) f) ∧
     (∀ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsSmoothManifold M → IsSmoothManifold N →
        IsSurjectiveSubmersion f → IsRegularEpiIn IsSmoothManifold f) ∧
     (∃ (M N : SmoothPremanifold) (f : SmoothHom M N),
        IsSmoothManifold M ∧ IsSmoothManifold N ∧
        IsRegularEpiIn (fun _ => True) f ∧ IsRegularEpiIn IsSmoothManifold f ∧
        ¬ IsSubmersion f)) := by
  sorry

end OMA.S_mo_259652
