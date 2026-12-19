import Mathlib

/-!
# Real part of a holomorphic section of a vector bundle

Source: https://mathoverflow.net/questions/372257
Credit: @bufoproover

Let F → M be a holomorphic vector bundle over a complex manifold M, and let
s be a nowhere-zero section. Let E be the complexification of F and suppose
that E admits a holomorphic structure, whose transition maps need not be
the ones induced by F. Let ∇ be the Chern connection of E.

The section s is the real part of a holomorphic section if there are a
holomorphic section v of E and a real section t with v = s + i t in a
trivialization. Is there a coordinate-free expression of this condition,
in the form of Cauchy–Riemann equations? The source mentions the example
F = TM, where it checks holomorphicity of the (1,0)-component s − iJs,
and is particularly interested in Riemann surfaces without restricting
the question to them.

The complexification is over ℝ after forgetting the complex scalars on F.
The map c identifies a pair (a, b) with a + i b in the complexified fibre.
The real inclusion and the real-part projection are smooth, but they need
not be holomorphic. The sections s and t are smooth and global, and v is
holomorphic on all of M.

The coordinate-free criterion is that there exist a global real section t
such that ∇^{0,1}t = i ∇^{0,1}s, with s and t included in E. Only the
(0,1) part of the Chern connection is needed. Its action on a section u,
evaluated on a real tangent vector X, is represented in a holomorphic
trivialization by (d u(X) + i d u(i X)) / 2.
-/

namespace OMA.S_mo_372257

open Bundle
open scoped Manifold ContDiff

variable {M V A B : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [TopologicalSpace M] [ChartedSpace V M]
variable [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedSpace ℝ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
variable {F E : M → Type*}
variable [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
variable [∀ x, NormedSpace ℝ (F x)]
variable [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
variable [∀ x, NormedSpace ℝ (E x)]
variable [TopologicalSpace (TotalSpace A F)] [FiberBundle A F]
variable [TopologicalSpace (TotalSpace B E)] [FiberBundle B E]

noncomputable def dolbeault [VectorBundle ℂ B E]
    (u : ∀ x, E x) (x : M) (X : TangentSpace 𝓘(ℝ, V) x) : E x :=
  let e := trivializationAt B E x
  let d := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B)
    (fun y => (e (TotalSpace.mk' B y (u y))).2) x
  let JX : V := Complex.I • (show V from X)
  let dX : B := d X
  let dJX : B := d (show TangentSpace 𝓘(ℝ, V) x from JX)
  (trivializationAt B E x).symmL ℂ x
    ((2 : ℂ)⁻¹ • (dX + Complex.I • dJX))

theorem main : ∀
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [T2Space M] [SecondCountableTopology M]
    [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ B]
    [∀ x, IsScalarTower ℝ ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
    [IsManifold 𝓘(ℂ, V) ω M]
    [VectorBundle ℂ A F] [ContMDiffVectorBundle ω A F 𝓘(ℂ, V)]
    [VectorBundle ℂ B E] [ContMDiffVectorBundle ω B E 𝓘(ℂ, V)]
    (c : ∀ x, (F x × F x) ≃ₗ[ℝ] E x)
    (hc : ∀ (x : M) (a b : F x), c x (-b, a) = Complex.I • c x (a, b))
    (hι : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, A)) (𝓘(ℝ, V).prod 𝓘(ℝ, B)) ∞
      (fun p : TotalSpace A F => (⟨p.proj, c p.proj (p.snd, 0)⟩ : TotalSpace B E)))
    (hre : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, B)) (𝓘(ℝ, V).prod 𝓘(ℝ, A)) ∞
      (fun p : TotalSpace B E =>
        (⟨p.proj, ((c p.proj).symm p.snd).1⟩ : TotalSpace A F)))
    (s : ∀ x, F x)
    (hs : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, A)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace A F)))
    (hs₀ : ∀ x, s x ≠ 0),
    (∃ (v : ∀ x, E x) (t : ∀ x, F x),
      MDifferentiable 𝓘(ℂ, V) (𝓘(ℂ, V).prod 𝓘(ℂ, B))
        (fun x => (⟨x, v x⟩ : TotalSpace B E)) ∧
      ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, A)) ∞
        (fun x => (⟨x, t x⟩ : TotalSpace A F)) ∧
      ∀ x, v x = c x (s x, t x)) ↔
    (∃ t : ∀ x, F x,
      ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, A)) ∞
        (fun x => (⟨x, t x⟩ : TotalSpace A F)) ∧
      ∀ (x : M) (X : TangentSpace 𝓘(ℝ, V) x),
        dolbeault (V := V) (B := B) (fun y => c y (t y, 0)) x X =
          Complex.I • dolbeault (V := V) (B := B) (fun y => c y (s y, 0)) x X) := by
  sorry

end OMA.S_mo_372257
