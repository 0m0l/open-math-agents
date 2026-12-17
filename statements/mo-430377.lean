import Mathlib

/-!
# Vanishing of higher limits for split-surjective inverse systems over ℕ^J

Source: https://mathoverflow.net/questions/430377

For a directed poset $I = \mathbb{N}^J$ with an infinite set $J$ (ordered
pointwise by $f \le g \iff \forall j \in J,\, f(j) \le g(j)$), does the
condition that all connecting maps of an inverse system $X$ of complex vector
spaces indexed by $I$ are split surjective imply that all higher derived limits
$\lim^n X$ ($n \ge 1$), and in particular $\lim^1 X$, vanish?

We formalize the claim for $\lim^1 X$ via the standard Roos cochain complex
for inverse systems of $\mathbb{C}$-vector spaces over $\mathbb{N}^J$. The
statement is false (even for $J = \mathbb{N}$).
-/

namespace OMA.S_mo_430377

/-- An inverse system of complex vector spaces indexed by a preordered set `I`. -/
structure InverseSystem (I : Type) [Preorder I] where
  obj : I → Type
  [addCommGroup : ∀ i, AddCommGroup (obj i)]
  [module : ∀ i, Module ℂ (obj i)]
  map : ∀ {i j : I}, i ≤ j → obj j →ₗ[ℂ] obj i
  map_id : ∀ i x, map (le_refl i) x = x
  map_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) x,
    map hij (map hjk x) = map (le_trans hij hjk) x

scoped instance instAddCommGroup {I : Type} [Preorder I] (X : InverseSystem I) (i : I) :
    AddCommGroup (X.obj i) := X.addCommGroup i

scoped instance instModule {I : Type} [Preorder I] (X : InverseSystem I) (i : I) :
    Module ℂ (X.obj i) := X.module i

/-- An inverse system has split-surjective connecting maps if every `map hij` admits a
`ℂ`-linear right inverse. -/
def SplitSurjective {I : Type} [Preorder I] (X : InverseSystem I) : Prop :=
  ∀ {i j : I} (hij : i ≤ j), ∃ s : X.obj i →ₗ[ℂ] X.obj j, ∀ x, X.map hij (s x) = x

/-- 0-cochains of the Roos complex of `X`. -/
def RoosC0 {I : Type} [Preorder I] (X : InverseSystem I) : Type :=
  ∀ i : I, X.obj i

/-- 1-cochains of the Roos complex of `X`. -/
def RoosC1 {I : Type} [Preorder I] (X : InverseSystem I) : Type :=
  ∀ i₀ i₁ : I, i₀ ≤ i₁ → X.obj i₀

/-- 2-cochains of the Roos complex of `X`. -/
def RoosC2 {I : Type} [Preorder I] (X : InverseSystem I) : Type :=
  ∀ i₀ i₁ i₂ : I, i₀ ≤ i₁ → i₁ ≤ i₂ → X.obj i₀

/-- The 0-th Roos differential `d⁰ : C⁰ → C¹`. -/
def roosD0 {I : Type} [Preorder I] (X : InverseSystem I) (x : RoosC0 X) : RoosC1 X :=
  fun i₀ i₁ h => X.map h (x i₁) - x i₀

/-- The 1-st Roos differential `d¹ : C¹ → C²`. -/
def roosD1 {I : Type} [Preorder I] (X : InverseSystem I) (c : RoosC1 X) : RoosC2 X :=
  fun i₀ i₁ i₂ h01 h12 => X.map h01 (c i₁ i₂ h12) - c i₀ i₂ (le_trans h01 h12) + c i₀ i₁ h01

/-- Vanishing of `lim¹ X` expressed via exactness of the Roos complex at degree 1:
every 1-cocycle (`d¹ c = 0`) is a 1-coboundary (`∃ x, d⁰ x = c`). -/
def Lim1Vanishes {I : Type} [Preorder I] (X : InverseSystem I) : Prop :=
  ∀ c : RoosC1 X, (∀ i₀ i₁ i₂ h01 h12, roosD1 X c i₀ i₁ i₂ h01 h12 = 0) →
    ∃ x : RoosC0 X, roosD0 X x = c

/-- Does split surjectivity of all connecting maps of an inverse system of complex vector spaces
indexed by `ℕ^J` (for infinite `J`, ordered pointwise) imply `lim¹ X = 0`? -/
theorem main : ∀ (J : Type) [Infinite J] (X : InverseSystem (J → ℕ)),
    SplitSurjective X → Lim1Vanishes X := by
  sorry

end OMA.S_mo_430377
