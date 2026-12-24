import Mathlib

/-!
# The Fourier transform of a compactly supported smooth function on Lie groups over Q_S

Source: https://mathoverflow.net/questions/403332
Credit: @TeranUpchurch

Question (MathOverflow 403332, posed by user938363):
Given a semisimple Lie group `G` over `ℚ` and a finite set `S` of places containing `∞` and
finitely many non-Archimedean places, Arthur's Paley-Wiener theorem defines an operator-valued
Fourier transform `π_B(σ_∞, λ_∞)(f_∞)` at the Archimedean place, while the Bernstein-Deligne-Kazhdan
trace Paley-Wiener theorem defines a trace-valued Fourier transform `Tr π_{P_v}(σ_v, λ_v)(f_v)`
at each non-Archimedean place `v`. How can these two definitions be combined to obtain the
Fourier transform of `f ∈ C_c^∞(G(ℚ_S), K_∞)`, and does it agree with the global induced operator?

Mathematical formulation (all built directly from Mathlib):
* Since `S` is finite, `G(ℚ_S) = ∏_{v ∈ S} G(ℚ_v)` is a finite direct product of locally compact
  measure spaces `(G v, μ v)` with product measure `Measure.pi μ`, and every function in the
  algebraic tensor product `C_c^∞(G(ℝ), K_∞) ⊗ ⨂_{v ∈ S_fin} C_c^∞(G(ℚ_v))` is a finite sum
  `finiteTensorSumFun f : g ↦ ∑ r : R, ∏ v : S, f r v (g v)` of pure tensors.
* On any finite-dimensional `K_v`-isotypic / open-compact-fixed representation block `ρ v` of
  dimension `d v`, the local operator-valued Fourier transform is the Bochner integral
  `localFourierOp (μ v) (f r v) (ρ v) = ∫ g_v, f r v g_v • ρ v g_v ∂(μ v)`, and the global
  external tensor product representation is the Kronecker product `tensorRep ρ`.
* `main` asserts both parts of the affirmative answer:
  1. The global induced Fourier operator `globalFourierOp μ (finiteTensorSumFun f) ρ` equals
     the sum of Kronecker products of the local Fourier operators;
  2. Its global trace equals the sum of products of the local traces, combining the Archimedean
     operator-valued Fourier transform with the non-Archimedean trace Fourier transforms.
-/

namespace OMA.S_mo_403332

open MeasureTheory

/-- Entrywise Bochner integral giving the local operator-valued Fourier transform
`∫_{G} f(g) ρ(g) dμ(g)` on a `d`-dimensional representation block `ρ`. -/
noncomputable def localFourierOp {G : Type} [MeasurableSpace G] (μ : Measure G)
    {d : ℕ} (f : G → ℂ) (ρ : G → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ g, f g * ρ g i j ∂μ

/-- External tensor product (Kronecker product) of local finite-dimensional representations
`ρ v` over a finite set of places `S`. -/
def tensorRep {S : Type} [Fintype S] {G : S → Type} {d : S → ℕ}
    (ρ : ∀ v : S, G v → Matrix (Fin (d v)) (Fin (d v)) ℂ)
    (g : ∀ v : S, G v) :
    Matrix (∀ v : S, Fin (d v)) (∀ v : S, Fin (d v)) ℂ :=
  Matrix.of fun i j => ∏ v : S, ρ v (g v) (i v) (j v)

/-- A finite sum of pure tensor test functions `g ↦ ∑ r, ∏ v, f r v (g v)` on the finite
product group `∏_{v ∈ S} G v`. -/
def finiteTensorSumFun {S : Type} [Fintype S] {G : S → Type} {R : Type} [Fintype R]
    (f : R → ∀ v : S, G v → ℂ) (g : ∀ v : S, G v) : ℂ :=
  ∑ r : R, ∏ v : S, f r v (g v)

/-- The global induced Fourier operator `∫_{∏ G_v} F(g) (⨂_v ρ_v(g_v)) d(∏ μ_v)(g)` on
the product group `G(ℚ_S)`. -/
noncomputable def globalFourierOp {S : Type} [Fintype S] {G : S → Type}
    [∀ v, MeasurableSpace (G v)] (μ : ∀ v, Measure (G v))
    {d : S → ℕ} (F : (∀ v : S, G v) → ℂ)
    (ρ : ∀ v : S, G v → Matrix (Fin (d v)) (Fin (d v)) ℂ) :
    Matrix (∀ v : S, Fin (d v)) (∀ v : S, Fin (d v)) ℂ :=
  Matrix.of fun i j => ∫ g, F g * tensorRep ρ g i j ∂(Measure.pi μ)

/-- Kronecker (tensor) product of a family of finite-dimensional complex matrices indexed by
a finite set of places `S`. -/
def kroneckerProd {S : Type} [Fintype S] {d : S → ℕ}
    (A : ∀ v : S, Matrix (Fin (d v)) (Fin (d v)) ℂ) :
    Matrix (∀ v : S, Fin (d v)) (∀ v : S, Fin (d v)) ℂ :=
  Matrix.of fun i j => ∏ v : S, A v (i v) (j v)

/-- MathOverflow 403332: On a finite product `G(ℚ_S) = ∏_{v ∈ S} G_v` with sigma-finite
measures `μ v` and a finite sum of pure tensor test functions `F = ∑_r ⨂_v f_{r,v}`,
the global induced Fourier operator equals the sum of Kronecker products of the local
Fourier operators, and its trace equals the sum of products of the local traces. -/
theorem main :
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (G : S → Type) [∀ v, MeasurableSpace (G v)]
      (μ : ∀ v, Measure (G v)) [∀ v, SigmaFinite (μ v)]
      (d : S → ℕ)
      (ρ : ∀ v : S, G v → Matrix (Fin (d v)) (Fin (d v)) ℂ)
      (R : Type) [Fintype R]
      (f : R → ∀ v : S, G v → ℂ),
      (∀ (r : R) (v : S) (i j : Fin (d v)),
        Integrable (fun g => f r v g * ρ v g i j) (μ v)) →
      globalFourierOp μ (finiteTensorSumFun f) ρ =
        ∑ r : R, kroneckerProd (fun v => localFourierOp (μ v) (f r v) (ρ v)) ∧
      Matrix.trace (globalFourierOp μ (finiteTensorSumFun f) ρ) =
        ∑ r : R, ∏ v : S, Matrix.trace (localFourierOp (μ v) (f r v) (ρ v)) := by
  sorry

end OMA.S_mo_403332
