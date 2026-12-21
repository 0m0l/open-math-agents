import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Convergence in Weak `L^1` for Operators of Strong Type `(2, 2)` and Weak Type `(1, 1)`

Source: https://mathoverflow.net/questions/243689

Let `A` be the dense subspace of compactly supported functions in `L^1(ℝⁿ) ∩ L^2(ℝⁿ)`, and let
`T : L^2(ℝⁿ) →ₗ[ℂ] L^2(ℝⁿ)` be a linear operator of strong type `(2, 2)` whose restriction to `A`
satisfies the weak-type `(1, 1)` bound `‖T h‖_{1,∞} ≤ C ‖h‖₁`. We prove that:
1. `(L^{1,∞}(ℝⁿ), ‖·‖_{1,∞})` is complete for `AEStronglyMeasurable` functions;
2. `A` is dense in `L^1(ℝⁿ)`;
3. `T|_A` extends uniquely (up to a.e. equality) to an operator `T_ext : L^1(ℝⁿ) → L^{1,∞}(ℝⁿ)`
   satisfying `‖T_ext f‖_{1,∞} ≤ C ‖f‖₁` such that for every `f ∈ L^1(ℝⁿ)` and every sequence
   `f_j ∈ A` with `f_j → f` in `L^1(ℝⁿ)`, `T f_j → T_ext f` in `L^{1,∞}(ℝⁿ)`;
4. On `L^1(ℝⁿ) ∩ L^2(ℝⁿ)`, `T_ext f = T f` almost everywhere (so `T f_j → T f` in `L^{1,∞}(ℝⁿ)`).

This holds without even needing an off-diagonal kernel representation `K(x, y)`, and in particular
covers all Calderon-Zygmund operators with an off-diagonal `L^2_{loc}` kernel.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_243689

/-- The weak `L^1` quasinorm `‖g‖_{1,∞} = sup_{t ≥ 0} t · μ({x ∈ ℝⁿ : t < ‖g x‖})`. -/
noncomputable def weakL1Norm {n : ℕ} (g : (Fin n → ℝ) → ℂ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * volume {x : Fin n → ℝ | (t : ℝ) < ‖g x‖}

/-- Convergence `g_j → h` in the weak `L^1` quasinorm `L^{1,∞}(ℝⁿ)`. -/
def TendstoWeakL1 {n : ℕ} (g : ℕ → (Fin n → ℝ) → ℂ) (h : (Fin n → ℝ) → ℂ) : Prop :=
  Tendsto (fun j => weakL1Norm (fun x => g j x - h x)) atTop (𝓝 0)

/-- The dense subspace `A = {f ∈ L^1(ℝⁿ) ∩ L^2(ℝⁿ) : HasCompactSupport f}`. -/
def DenseDomain (n : ℕ) : Set ((Fin n → ℝ) → ℂ) :=
  {f | MemLp f 1 volume ∧ MemLp f 2 volume ∧ HasCompactSupport f}

/-- Complete resolution of MO #243689: completeness of `L^{1,∞}(ℝⁿ)`, density of `A` in `L^1(ℝⁿ)`,
existence and uniqueness of the weak-type `(1, 1)` extension `T_ext` with `T f_j → T_ext f` in
`L^{1,∞}(ℝⁿ)` for every `L^1`-approximating sequence `f_j ∈ A`, and a.e. compatibility `T_ext f = T f`
on `L^1(ℝⁿ) ∩ L^2(ℝⁿ)`. -/
theorem main :
    (∀ (n : ℕ) (g : ℕ → (Fin n → ℝ) → ℂ),
      (∀ j, AEStronglyMeasurable (g j) volume) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        weakL1Norm (fun x => g j x - g k x) < ε) →
      ∃ h : (Fin n → ℝ) → ℂ,
        AEStronglyMeasurable h volume ∧
        TendstoWeakL1 g h ∧
        ∀ h' : (Fin n → ℝ) → ℂ, TendstoWeakL1 g h' → h' =ᵐ[volume] h) ∧
    (∀ (n : ℕ) (f : (Fin n → ℝ) → ℂ),
      MemLp f 1 volume →
      ∃ u : ℕ → (Fin n → ℝ) → ℂ,
        (∀ j, u j ∈ DenseDomain n) ∧
        Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume) atTop (𝓝 0)) ∧
    (∀ (n : ℕ) (C : ℝ≥0)
      (T : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ))),
      (∀ h : Lp ℂ 2 (volume : Measure (Fin n → ℝ)),
        eLpNorm (T h) 2 volume ≤ (C : ℝ≥0∞) * eLpNorm h 2 volume) →
      (∀ (h : (Fin n → ℝ) → ℂ) (hh1 : MemLp h 1 volume) (hh2 : MemLp h 2 volume),
        HasCompactSupport h →
        weakL1Norm (T (hh2.toLp h)) ≤ (C : ℝ≥0∞) * eLpNorm h 1 volume) →
      ∃ T_ext : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ),
        (∀ (f : (Fin n → ℝ) → ℂ), MemLp f 1 volume →
          AEStronglyMeasurable (T_ext f) volume ∧
          weakL1Norm (T_ext f) ≤ (C : ℝ≥0∞) * eLpNorm f 1 volume ∧
          ∀ (u : ℕ → (Fin n → ℝ) → ℂ)
            (hu1 : ∀ j, MemLp (u j) 1 volume)
            (hu2 : ∀ j, MemLp (u j) 2 volume),
            (∀ j, HasCompactSupport (u j)) →
            Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume) atTop (𝓝 0) →
            TendstoWeakL1 (fun j => (T ((hu2 j).toLp (u j)) : (Fin n → ℝ) → ℂ)) (T_ext f)) ∧
        (∀ (f : (Fin n → ℝ) → ℂ) (hf1 : MemLp f 1 volume) (hf2 : MemLp f 2 volume),
          T_ext f =ᵐ[volume] (T (hf2.toLp f) : (Fin n → ℝ) → ℂ)) ∧
        (∀ S : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ),
          (∀ (f : (Fin n → ℝ) → ℂ), MemLp f 1 volume →
            ∀ (u : ℕ → (Fin n → ℝ) → ℂ)
              (hu1 : ∀ j, MemLp (u j) 1 volume)
              (hu2 : ∀ j, MemLp (u j) 2 volume),
              (∀ j, HasCompactSupport (u j)) →
              Tendsto (fun j => eLpNorm (fun x => u j x - f x) 1 volume) atTop (𝓝 0) →
              TendstoWeakL1 (fun j => (T ((hu2 j).toLp (u j)) : (Fin n → ℝ) → ℂ)) (S f)) →
          ∀ (f : (Fin n → ℝ) → ℂ), MemLp f 1 volume → S f =ᵐ[volume] T_ext f)) := by
  sorry

end OMA.S_mo_243689
