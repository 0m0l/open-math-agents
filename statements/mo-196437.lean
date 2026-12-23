import Mathlib

/-!
# Actions of cofibrations and induced maps of cofibres

Source: https://mathoverflow.net/questions/196437

For a square of based maps with horizontal cofibrations `j : A → X` and
`j' : A' → X'`, let `H` be a based homotopy from `g ∘ j` to `j' ∘ f`.
It induces a map `g_H : C → C'` of homotopy cofibres. The question asks
whether for every based homotopy class `ξ : Σ A → C'` there is another
square homotopy `K` such that `g_H` is based homotopic to `(g_K)^ξ`,
where the action pinches the cone into a cone followed by a suspension.

We work with compactly generated spaces and based homotopy extension.
The source is the reduced mapping cone. Since the target horizontal map
is a cofibration, we use the quotient `X'/j'(A')` for the target homotopy
cofibre. A suspension map is represented on its cylinder with both ends
and the basepoint line sent to the basepoint. We specify the endpoints
of the requested homotopy on the two sets of generators of the cone:
on the cone cylinder the whisker traverses the square homotopy and then
the collapsed target cone. The action concatenates the suspension map
after that path. Quantifying over representatives of `ξ` gives the
question about based homotopy classes.
-/

namespace OMA.S_mo_196437

open unitInterval

structure BasedHomotopy {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (u v : A → X) extends C(I × A, X) where
  at_zero : ∀ a, toContinuousMap (0, a) = u a
  at_one : ∀ a, toContinuousMap (1, a) = v a
  at_base : ∀ t, toContinuousMap (t, a₀) = u a₀

def Cofibration {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (j : C(A, X)) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (u : C(X, Y)) (h : C(I × A, Y)),
    (∀ a, h (0, a) = u (j a)) →
    (∀ t, h (t, a₀) = u (j a₀)) →
    ∃ k : C(I × X, Y), (∀ x, k (0, x) = u x) ∧
      (∀ t a, k (t, j a) = h (t, a))

inductive ConeRel {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (j : C(A, X)) : X ⊕ (I × A) → X ⊕ (I × A) → Prop
  | attach (a : A) : ConeRel a₀ j (.inr (0, a)) (.inl (j a))
  | tip (a : A) : ConeRel a₀ j (.inr (1, a)) (.inl (j a₀))
  | base (t : I) : ConeRel a₀ j (.inr (t, a₀)) (.inl (j a₀))

def Cone {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (j : C(A, X)) := Quot (ConeRel a₀ j)

instance {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {a₀ : A} {j : C(A, X)} : TopologicalSpace (Cone a₀ j) :=
  inferInstanceAs (TopologicalSpace (Quot (ConeRel a₀ j)))

def incl {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (j : C(A, X)) (x : X) : Cone a₀ j := Quot.mk _ (.inl x)

def cyl {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (j : C(A, X)) (t : I) (a : A) : Cone a₀ j := Quot.mk _ (.inr (t, a))

def CollapseRel {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (j : C(A, X)) (x y : X) : Prop :=
  ∃ a : A, x = j a ∧ y = j a₀

def Collapse {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (j : C(A, X)) := Quot (CollapseRel a₀ j)

instance {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {a₀ : A} {j : C(A, X)} : TopologicalSpace (Collapse a₀ j) :=
  inferInstanceAs (TopologicalSpace (Quot (CollapseRel a₀ j)))

def quotient {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (a₀ : A) (j : C(A, X)) : C(X, Collapse a₀ j) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

noncomputable def whiskerPath {A X B Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace Y]
    {a₀ : A} {b₀ : B} {j : C(A, X)} {j' : C(B, Y)}
    {f : C(A, B)} {g : C(X, Y)}
    (H : BasedHomotopy a₀ (g ∘ j) (j' ∘ f)) (a : A) :
    Path (quotient b₀ j' (g (j a))) (quotient b₀ j' (j' b₀)) :=
  let p : Path (quotient b₀ j' (g (j a))) (quotient b₀ j' (j' b₀)) :=
    { toFun := fun t => quotient b₀ j' (H.toContinuousMap (t, a))
      continuous_toFun := (quotient b₀ j').continuous.comp
        (H.toContinuousMap.continuous.comp (continuous_id.prodMk continuous_const))
      source' := congrArg (quotient b₀ j') (H.at_zero a)
      target' := (congrArg (quotient b₀ j') (H.at_one a)).trans
        (Quot.sound ⟨f a, rfl, rfl⟩) }
  p.trans (Path.refl _)

def suspensionPath {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    {a₀ : A} {y₀ : Y}
    (ξ : BasedHomotopy a₀ (fun _ => y₀) (fun _ => y₀)) (a : A) : Path y₀ y₀ where
  toFun t := ξ.toContinuousMap (t, a)
  continuous_toFun := ξ.toContinuousMap.continuous.comp
    (continuous_id.prodMk continuous_const)
  source' := ξ.at_zero a
  target' := ξ.at_one a

theorem main :
    ∀ {A X B Y : Type} [TopologicalSpace A] [TopologicalSpace X]
      [TopologicalSpace B] [TopologicalSpace Y]
      [CompactlyGeneratedSpace A] [CompactlyGeneratedSpace X]
      [CompactlyGeneratedSpace B] [CompactlyGeneratedSpace Y]
      (a₀ : A) (b₀ : B) (j : C(A, X)) (j' : C(B, Y))
      (f : C(A, B)) (g : C(X, Y)),
      Cofibration a₀ j → Cofibration b₀ j' →
      f a₀ = b₀ → g (j a₀) = j' b₀ →
      ∀ (H : BasedHomotopy a₀ (g ∘ j) (j' ∘ f))
        (ξ : BasedHomotopy a₀ (fun _ => quotient b₀ j' (j' b₀))
          (fun _ => quotient b₀ j' (j' b₀))),
        ∃ (K : BasedHomotopy a₀ (g ∘ j) (j' ∘ f))
          (L : C(I × Cone a₀ j, Collapse b₀ j')),
          (∀ t, L (t, incl a₀ j (j a₀)) = quotient b₀ j' (j' b₀)) ∧
          (∀ x, L (0, incl a₀ j x) = quotient b₀ j' (g x)) ∧
          (∀ t a, L (0, cyl a₀ j t a) = whiskerPath H a t) ∧
          (∀ x, L (1, incl a₀ j x) = quotient b₀ j' (g x)) ∧
          (∀ t a, L (1, cyl a₀ j t a) =
            ((whiskerPath K a).trans (suspensionPath ξ a)) t) := by
  sorry

end OMA.S_mo_196437
