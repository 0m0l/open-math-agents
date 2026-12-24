import Mathlib

/-!
# If the anticanonical bundle is nef, must it have an effective multiple?

Source: https://mathoverflow.net/questions/231303
Credit: @qadmium
Conventions: complex projective varieties as in Bauer–Peternell (arXiv:math/0310484). Anti A k is the kth power of det(TX). Use the ample-plus-nef criterion: an ample twist stays ample after every nonnegative power, and conversely taking degrees on curves recovers nefness. Projectivity follows at k = 0. Question 2 uses an ample effective Cartier divisor H = (h). Local lifts agree modulo h and define a regular section on H, in the sense of Stacks 01WZ. Its local lifts need not form a section on X. A compatible atlas allows the necessary local frames and lifts.
-/

namespace OMA.S_mo_231303

open scoped Topology

abbrev Chart (n : ℕ) := Fin n → ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Chart n)
abbrev Transition (X : Type) := X → X → X → ℂ

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def Compatible (A B : Atlas n X) : Prop :=
  ∀ i j x : X, x ∈ (A i).source → x ∈ (B j).source →
    DifferentiableAt ℂ (fun z => B j ((A i).symm z)) (A i x)

def IsAtlas (A : Atlas n X) : Prop :=
  (∀ x : X, x ∈ (A x).source) ∧ Compatible A A

def Line (A : Atlas n X) (L : Transition X) : Prop :=
  (∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
    L i j x ≠ 0 ∧ DifferentiableAt ℂ (fun z => L i j ((A i).symm z)) (A i x)) ∧
  ∀ i j k x, x ∈ (A i).source → x ∈ (A j).source → x ∈ (A k).source →
    L i k x = L j k x * L i j x

def SectionOf (A : Atlas n X) (L : Transition X) (s : X → X → ℂ) : Prop :=
  (∀ i x, x ∈ (A i).source → DifferentiableAt ℂ (fun z => s i ((A i).symm z)) (A i x)) ∧
  ∀ i j x, x ∈ (A i).source → x ∈ (A j).source → s j x = L i j x * s i x

def Ample (A : Atlas n X) (L : Transition X) : Prop :=
  Line A L ∧ ∃ (k d : ℕ) (s : Fin (d+1) → X → X → ℂ), 0 < k ∧
    (∀ j, SectionOf A (fun a b x => L a b x ^ k) (s j)) ∧
    (∀ x y : X, ∀ c : ℂ, c ≠ 0 → (∀ j, s j x x = c * s j y y) → x = y) ∧
    ∀ x : X, ∃ j, s j x x ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun z => fun i =>
        s i x ((A x).symm z) / s j x ((A x).symm z)) (A x x))

noncomputable def Anti (A : Atlas n X) (k : ℕ) : Transition X :=
  fun i j x => LinearMap.det
    (fderiv ℂ (fun z => A j ((A i).symm z)) (A i x)).toLinearMap ^ k

def NefAnticanonical (A : Atlas n X) : Prop :=
  ∃ L : Transition X, ∀ k : ℕ, Ample A (fun i j x => L i j x * Anti A k i j x)

def GermMultiple (z : Chart n) (f h : Chart n → ℂ) : Prop :=
  ∃ u : Chart n → ℂ, AnalyticAt ℂ u z ∧ ∀ᶠ y in 𝓝 z, f y = u y * h y

def EffectiveOn (A : Atlas n X) (m : ℕ) (h : X → X → ℂ) : Prop :=
  ∃ s : X → X → ℂ,
    (∀ i x, x ∈ (A i).source →
      let z := A i x
      let F := fun y => s i ((A i).symm y)
      let H := fun y => h i ((A i).symm y)
      AnalyticAt ℂ F z ∧
        ∀ a : Chart n → ℂ, AnalyticAt ℂ a z →
          GermMultiple z (fun y => a y * F y) H → GermMultiple z a H) ∧
    ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      GermMultiple (A i x)
        (fun y => let p := (A i).symm y
                  s j p - Anti A m i j p * s i p)
        (fun y => h i ((A i).symm y))

def GlobalQuestion : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] (A : Atlas n X), IsAtlas A → NefAnticanonical A →
    ∃ m : ℕ, 0 < m ∧ ∃ s, SectionOf A (Anti A m) s ∧ ∃ x, s x x ≠ 0

def RestrictionQuestion : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] (A : Atlas n X), IsAtlas A → NefAnticanonical A →
    ∃ m : ℕ, 0 < m ∧ ∃ (B : Atlas n X) (L : Transition X) (h : X → X → ℂ),
      IsAtlas B ∧ Compatible A B ∧ Compatible B A ∧ Ample B L ∧
      SectionOf B L h ∧ (∃ x, h x x ≠ 0) ∧ EffectiveOn B m h

theorem main : GlobalQuestion ∧ RestrictionQuestion := by
  sorry

end OMA.S_mo_231303
