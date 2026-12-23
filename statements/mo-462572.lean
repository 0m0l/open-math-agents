import Mathlib

/-!
# Symmetric differential forms on moduli space of curves

Source: https://mathoverflow.net/questions/462572
Credit: @qadmium
Conventions: existence for some stable type (g,n) and some k > 1 over ℂ. HasForm keeps all three parameters explicit.
Use the marked nodal families and morphisms of Robbin and Salamon, arXiv:math/0407090, §§3–6. The arithmetic genus equals the genus of a regular fiber (Lemma 4.6). Universal unfoldings supply orbifold charts, and every test family maps locally to one, so natural symmetric tensors are exactly sections on the stack. Holomorphicity includes the discriminant. Proper-stack GAGA (Porta and Yu, arXiv:1412.5166, Thm 1.2) identifies these with regular sections.
-/

namespace OMA.S_mo_462572

open Filter Topology
open scoped ContDiff Manifold

abbrev E (d : ℕ) := Fin d → ℂ

structure Family (d n : ℕ) where
  X : Type
  top : TopologicalSpace X
  charts : @ChartedSpace (E (d + 1)) _ X top
  U : Set (E d)
  proj : X → E d
  mark : Fin n → E d → X

variable {d e n : ℕ}

abbrev Fiber (F : Family d n) (b : E d) := {x : F.X // F.proj x = b}

def Regular (F : Family d n) (x : F.X) : Prop :=
  letI := F.top
  letI := F.charts
  Function.Surjective (mfderiv 𝓘(ℂ, E (d + 1)) 𝓘(ℂ, E d) F.proj x)

def Node (F : Family d n) (x : F.X) : Prop :=
  letI := F.top
  letI := F.charts
  ∃ (m : ℕ) (_ : d = m + 1) (u : F.X → ℂ × ℂ × E m) (v : E d → ℂ × E m),
    u x = 0 ∧ v (F.proj x) = 0 ∧
    ContMDiffAt 𝓘(ℂ, E (d + 1)) 𝓘(ℂ, ℂ × ℂ × E m) 1 u x ∧
    Function.Bijective (mfderiv 𝓘(ℂ, E (d + 1)) 𝓘(ℂ, ℂ × ℂ × E m) u x) ∧
    AnalyticAt ℂ v (F.proj x) ∧ Function.Bijective (fderiv ℂ v (F.proj x)) ∧
    ∀ᶠ y in 𝓝 x, v (F.proj y) = ((u y).1 * (u y).2.1, (u y).2.2)

def FiberHol (F : Family d n) (G : Family e n) (b : E d) (c : E e)
    (h : Fiber F b → Fiber G c) : Prop :=
  letI := F.top
  letI := F.charts
  letI := G.top
  letI := G.charts
  ∀ x : Fiber F b, ∃ H : F.X → G.X,
    ContMDiffAt 𝓘(ℂ, E (d + 1)) 𝓘(ℂ, E (e + 1)) 1 H x.val ∧
    ∀ᶠ y in 𝓝 x, H y.val = (h y).val

def FiberIso (F : Family d n) (G : Family e n) (b : E d) (c : E e)
    (h : Fiber F b ≃ Fiber G c) : Prop :=
  FiberHol F G b c h ∧ FiberHol G F c b h.symm ∧
    ∀ i, ∀ x : Fiber F b, x.val = F.mark i b → (h x).val = G.mark i c

def Stable (F : Family d n) (g : ℕ) : Prop :=
  letI := F.top
  letI := F.charts
  T2Space F.X ∧ SecondCountableTopology F.X ∧
  IsManifold 𝓘(ℂ, E (d + 1)) 1 F.X ∧
  IsOpen F.U ∧ IsConnected F.U ∧ Set.range F.proj = F.U ∧
  ContMDiff 𝓘(ℂ, E (d + 1)) 𝓘(ℂ, E d) 1 F.proj ∧
  (∀ K ⊆ F.U, IsCompact K → IsCompact (F.proj ⁻¹' K)) ∧
  (∀ x, Regular F x ∨ Node F x) ∧
  (∀ i, ContMDiffOn 𝓘(ℂ, E d) 𝓘(ℂ, E (d + 1)) 1 (F.mark i) F.U) ∧
  (∀ b ∈ F.U, (∀ i, F.proj (F.mark i b) = b ∧ Regular F (F.mark i b)) ∧
    Function.Injective (fun i => F.mark i b) ∧ ConnectedSpace (Fiber F b) ∧
    {h : Equiv.Perm (Fiber F b) | FiberIso F F b b h}.Finite) ∧
  ∃ b ∈ F.U, (∀ x : Fiber F b, Regular F x.val) ∧
    ∃ x : Fiber F b, Nonempty (Abelianization (FundamentalGroup (Fiber F b) x) ≃*
      Multiplicative (Fin (2 * g) → ℤ))

def Compares (F : Family d n) (G : Family e n) (f : E d → E e) : Prop :=
  letI := F.top
  letI := F.charts
  letI := G.top
  letI := G.charts
  Set.MapsTo f F.U G.U ∧ DifferentiableOn ℂ f F.U ∧
  ∃ H : F.X → G.X, ContMDiff 𝓘(ℂ, E (d + 1)) 𝓘(ℂ, E (e + 1)) 1 H ∧
    ∀ b ∈ F.U, ∃ h : Fiber F b ≃ Fiber G (f b), FiberIso F G b (f b) h ∧
      ∀ x : Fiber F b, H x.val = (h x).val

abbrev Tensor (d k : ℕ) := ContinuousMultilinearMap ℂ (fun _ : Fin k => E d) ℂ

def HasForm (g n k : ℕ) : Prop :=
  ∃ A : ∀ d : ℕ, Family d n → E d → Tensor d k,
    (∀ d (F : Family d n), Stable F g →
      (∀ v, DifferentiableOn ℂ (fun b => A d F b v) F.U) ∧
      ∀ b ∈ F.U, ∀ v (σ : Equiv.Perm (Fin k)), A d F b (v ∘ σ) = A d F b v) ∧
    (∀ d e (F : Family d n) (G : Family e n), Stable F g → Stable G g →
      ∀ f, Compares F G f → ∀ b ∈ F.U, ∀ v,
        A d F b v = A e G (f b) (fun i => fderiv ℂ f b (v i))) ∧
    ∃ (d : ℕ) (F : Family d n), Stable F g ∧ ∃ b ∈ F.U, ∃ v, A d F b v ≠ 0

theorem main :
    ∃ g n k : ℕ, 2 < 2 * g + n ∧ 1 < k ∧ HasForm g n k := by
  sorry

end OMA.S_mo_462572
