import Mathlib

/-!
MathOverflow 247913, https://mathoverflow.net/questions/247913.
We follow the body ("largest"). We use the smooth category of finite
dimensional, Hausdorff, second countable real manifolds without boundary.
A smooth structure is specified by its smooth parametrizations (plots)
and actual local coordinates. All maps here are total, with chart laws
required only on neighborhoods. The proof derives the ordinary coordinate
criterion for smooth maps from this presentation.
-/
open scoped Topology ContDiff
open Filter Function
noncomputable section
namespace OMA.S_mo_247913

structure Vec where
  V : Type
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [finite : FiniteDimensional ℝ V]

instance (D : Vec) : NormedAddCommGroup D.V := D.group
instance (D : Vec) : NormedSpace ℝ D.V := D.space
instance (D : Vec) : FiniteDimensional ℝ D.V := D.finite
instance : CoeSort Vec Type := ⟨Vec.V⟩

structure Space where
  X : Type
  [top : TopologicalSpace X]
  [haus : T2Space X]
  [count : SecondCountableTopology X]
  plot : (D : Vec) → (D → X) → D → Prop
  cont : ∀ {D : Vec} {p : D → X} {a : D}, plot D p a → ContinuousAt p a
  const : ∀ (D : Vec) (a : D) (x : X), plot D (fun _ => x) a
  localEq : ∀ {D : Vec} {p q : D → X} {a : D},
    plot D p a → q =ᶠ[𝓝 a] p → plot D q a
  chain : ∀ {D E : Vec} {p : D → X} {q : E → D} {a : E},
    plot D p (q a) → ContDiffAt ℝ ∞ q a → plot E (p ∘ q) a

instance (M : Space) : TopologicalSpace M.X := M.top
instance (M : Space) : T2Space M.X := M.haus
instance (M : Space) : SecondCountableTopology M.X := M.count
instance : CoeSort Space Type := ⟨Space.X⟩

/-- A local diffeomorphism to a vector space, specified near x. -/
structure Chart (M : Space) (x : M) where
  E : Vec
  c : M → E
  i : E → M
  cont : ContinuousAt c x
  left : ∀ᶠ y in 𝓝 x, i (c y) = y
  right : ∀ᶠ z in 𝓝 (c x), c (i z) = z
  forward : ∀ᶠ y in 𝓝 x, ∀ (D : Vec) (p : D → M) (a : D),
    p a = y → M.plot D p a → ContDiffAt ℝ ∞ (c ∘ p) a
  back : ∀ᶠ z in 𝓝 (c x), M.plot E i z

structure Obj where
  s : Space
  dim : ℕ
  atlas : ∀ x : s, ∃ C : Chart s x, Module.finrank ℝ C.E = dim

instance : CoeSort Obj Type := ⟨fun M => M.s.X⟩

def Smooth (M N : Obj) (f : M → N) : Prop :=
  ∀ ⦃D : Vec⦄ ⦃p : D → M⦄ ⦃a : D⦄, M.s.plot D p a → N.s.plot D (f ∘ p) a

/-- Surjectivity on tangent spaces, in local coordinates. -/
def Submersion (M N : Obj) (f : M → N) : Prop :=
  Smooth M N f ∧ ∀ (x : M) (A : Chart M.s x) (B : Chart N.s (f x)),
    Surjective (fderiv ℝ (B.c ∘ f ∘ A.i) (A.c x))

/-- A categorical pullback, including existence and uniqueness of every lift. -/
def PB (M N Z P : Obj) (f : M → N) (g : Z → N) (u : P → M) (v : P → Z) : Prop :=
  Smooth M N f ∧ Smooth Z N g ∧ Smooth P M u ∧ Smooth P Z v ∧
  f ∘ u = g ∘ v ∧ ∀ (W : Obj) (a : W → M) (b : W → Z),
    Smooth W M a → Smooth W Z b → f ∘ a = g ∘ b →
    ∃! l : W → P, Smooth W P l ∧ u ∘ l = a ∧ v ∘ l = b

/-- Coequalizer of some parallel pair in the smooth category. -/
def Regular (M N : Obj) (f : M → N) : Prop :=
  Smooth M N f ∧ ∃ (R : Obj) (a b : R → M),
    Smooth R M a ∧ Smooth R M b ∧ f ∘ a = f ∘ b ∧
    ∀ (W : Obj) (h : M → W), Smooth M W h → h ∘ a = h ∘ b →
      ∃! k : N → W, Smooth N W k ∧ k ∘ f = h

/-- A class of regular epimorphisms admitting base change along every smooth map. -/
def Universal (K : (M N : Obj) → (M → N) → Prop) : Prop :=
  ∀ (M N : Obj) (f : M → N), K M N f → Regular M N f ∧
    ∀ (Z : Obj) (g : Z → N), Smooth Z N g →
      (∃ (P : Obj) (u : P → M) (v : P → Z), PB M N Z P f g u v) ∧
      ∀ (P : Obj) (u : P → M) (v : P → Z), PB M N Z P f g u v → K P Z v

def SS (M N : Obj) (f : M → N) : Prop := Surjective f ∧ Submersion M N f

/-- Surjective submersions form the largest universal subclass of regular epis. -/
theorem main : Universal SS ∧ ∀ K, Universal K →
    ∀ (M N : Obj) (f : M → N), K M N f → SS M N f := by sorry

end OMA.S_mo_247913
