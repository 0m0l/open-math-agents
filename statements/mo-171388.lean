import Mathlib

/-!
# Formal vs analytic trivializations of line bundles

Source: https://mathoverflow.net/questions/171388
Credit: @qadmium
Conventions: L is defined on all of X. The normal bundle cases in the last sentence are
special interests, not assumptions. The question allows either type of neighborhood.
The formal frame is a compatible system of sections modulo I_Y^(k+1), invertible on Y
(Koike, arXiv:2409.20367, Lemma 3.1; GAGA on the projective thickenings).
For the Zariski alternative, t/s is a rational frame regular and invertible along Y.
Conversely a rational frame there gives s by its pole divisor and t by clearing those
poles. GAGA identifies the global holomorphic line bundles and sections with algebraic ones.
-/

namespace OMA.S_mo_171388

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

def SmoothDivisor (A : Atlas n X) (Y : Set X) (h : X → X → ℂ) : Prop :=
  (∃ B, Line A B ∧ SectionOf A B h) ∧
  (∀ i x, x ∈ (A i).source → (x ∈ Y ↔ h i x = 0)) ∧
  ∀ x ∈ Y, fderiv ℂ (fun z => h x ((A x).symm z)) (A x x) ≠ 0

def Congruent (A : Atlas n X) (h : X → X → ℂ) (k : ℕ)
    (i x : X) (s t : X → ℂ) : Prop :=
  ∃ a : Chart n → ℂ, AnalyticAt ℂ a (A i x) ∧
    ∀ᶠ z in 𝓝 (A i x),
      let y := (A i).symm z
      s y - t y = a z * h i y ^ (k + 1)

def FormalFrame (A : Atlas n X) (L : Transition X) (Y : Set X) (h : X → X → ℂ) : Prop :=
  ∃ (V : ℕ → X → Set X) (s : ℕ → X → X → ℂ),
    (∀ x ∈ Y, s 0 x x ≠ 0) ∧
    (∀ k, ∀ i ∈ Y, IsOpen (V k i) ∧ i ∈ V k i ∧ V k i ⊆ (A i).source ∧
      ∀ x ∈ V k i, DifferentiableAt ℂ (fun z => s k i ((A i).symm z)) (A i x)) ∧
    (∀ k, ∀ i ∈ Y, ∀ j ∈ Y, ∀ x ∈ Y ∩ V k i ∩ V k j,
      Congruent A h k i x (s k j) (fun y => L i j y * s k i y)) ∧
    ∀ k, ∀ i ∈ Y, Congruent A h k i i (s (k + 1) i) (s k i)

def AnalyticFrameNear (A : Atlas n X) (L : Transition X) (Y : Set X) : Prop :=
  ∃ (U : Set X) (s : X → X → ℂ), IsOpen U ∧ Y ⊆ U ∧
    (∀ i, ∀ x ∈ U ∩ (A i).source, s i x ≠ 0 ∧
      DifferentiableAt ℂ (fun z => s i ((A i).symm z)) (A i x)) ∧
    ∀ i j, ∀ x ∈ U ∩ (A i).source ∩ (A j).source, s j x = L i j x * s i x

def ZariskiFrameNear (A : Atlas n X) (L : Transition X) (Y : Set X) : Prop :=
  ∃ (B : Atlas n X) (P : Transition X) (s t : X → X → ℂ),
    IsAtlas B ∧ Compatible A B ∧ Compatible B A ∧
    (∀ i, (B i).source ⊆ (A i).source) ∧
    Line B P ∧ SectionOf B P s ∧ SectionOf B (fun i j x => P i j x * L i j x) t ∧
    ∀ x ∈ Y, s x x ≠ 0 ∧ t x x ≠ 0

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ConnectedSpace X] (A : Atlas n X), IsAtlas A → (∃ H, Ample A H) →
      ∀ (Y : Set X) (h : X → X → ℂ), SmoothDivisor A Y h →
      ∀ L : Transition X, Line A L → FormalFrame A L Y h →
        ZariskiFrameNear A L Y ∨ AnalyticFrameNear A L Y := by
  sorry

end OMA.S_mo_171388
