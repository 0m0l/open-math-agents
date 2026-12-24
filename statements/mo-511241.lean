import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# KN Stratification and Window Categories for `[𝔸^{n+1}/𝔾_m]` (MathOverflow 511241)

Formalizes the complete Kirwan–Ness (KN) stratification, Hilbert–Mumford criterion,
linearization sign comparison (`χ(t) = t` vs `χ(t) = t⁻¹`), relative canonical bundle
weight `ω_{𝔖/𝔛} = det(N_{{0}/𝔸^{n+1}})`, Koszul exactness on the semistable locus,
and Beilinson window graded Hom-spaces for the weight-1 action of `𝔾_m = ℂˣ` on
`𝔸^{n+1}` over `ℂ`.
-/

namespace OMA.S_mo_511241

/-- The weight-1 `𝔾_m = ℂˣ` action on `𝔸^{n+1} = Fin (n + 1) → ℂ`,
`t · (x₀, …, xₙ) = (t x₀, …, t xₙ)`. -/
def gmAction (n : ℕ) (t : ℂˣ) (x : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  (t : ℂ) • x

/-- The 1-parameter subgroup `λ_a : 𝔾_m → 𝔾_m`, `z ↦ z^a`, acting on `𝔸^{n+1}`. -/
def onePSAction (n : ℕ) (a : ℤ) (t : ℂˣ) (x : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  gmAction n (t ^ a) x

/-- Fixed-point locus of the 1-parameter subgroup `λ_a` in `𝔸^{n+1}`. -/
def fixedLocus (n : ℕ) (a : ℤ) : Set (Fin (n + 1) → ℂ) :=
  {x | ∀ t : ℂˣ, onePSAction n a t x = x}

/-- Topological contracting locus
`Y_{λ_a}(z) = { x ∈ 𝔸^{n+1} | lim_{t → 0, t ≠ 0} λ_a(t) · x = z }`. -/
def contractingLocus (n : ℕ) (a : ℤ) (z : Fin (n + 1) → ℂ) : Set (Fin (n + 1) → ℂ) :=
  {x | Filter.Tendsto (fun t : ℂ => t ^ a • x) (nhdsWithin 0 ({0}ᶜ)) (nhds z)}

/-- The `𝔾_m`-linearization `L(χ_c)` on the trivial geometric line bundle
`𝔸^{n+1} × ℂ → 𝔸^{n+1}` twisted by the character `χ_c(t) = t^c`:
`t · (x, y) = (t x, t^c y)`. -/
noncomputable def linearizedAction (n : ℕ) (c : ℤ) (t : ℂˣ) (p : (Fin (n + 1) → ℂ) × ℂ) :
    (Fin (n + 1) → ℂ) × ℂ :=
  (gmAction n t p.1, (t : ℂ) ^ c * p.2)

/-- `w ∈ ℤ` is the `λ_a`-weight on the geometric fiber `L(χ_c)|_z = {z} × ℂ`. -/
def HasFiberWeight (n : ℕ) (a c : ℤ) (z : Fin (n + 1) → ℂ) (w : ℤ) : Prop :=
  ∀ (t : ℂˣ) (y : ℂ), (linearizedAction n c (t ^ a) (z, y)).2 = (t : ℂ) ^ w * y

/-- Normalized Hilbert–Mumford numerical function
`μ(λ_a, L(χ_c)) = (-1 / |a|) · weight_{λ_a}(L(χ_c)|_{0})`. -/
noncomputable def hilbertMumfordSlope (a c : ℤ) : ℚ :=
  -((a * c : ℤ) : ℚ) / (|a| : ℚ)

/-- GIT unstable locus `X^u(L(χ_c))` via the Hilbert–Mumford criterion: points `x`
admitting a non-trivial 1-PS `λ_a` (`a ≠ 0`) that contracts `x` to a fixed point
`z ∈ fixedLocus n a` with strictly positive slope `μ(λ_a, L(χ_c)) > 0`. -/
def unstableLocus (n : ℕ) (c : ℤ) : Set (Fin (n + 1) → ℂ) :=
  {x | ∃ a : ℤ, a ≠ 0 ∧ (∃ z ∈ fixedLocus n a, x ∈ contractingLocus n a z) ∧
    0 < hilbertMumfordSlope a c}

/-- GIT semistable locus `X^{ss}(L(χ_c)) = 𝔸^{n+1} \ X^u(L(χ_c))`. -/
def semistableLocus (n : ℕ) (c : ℤ) : Set (Fin (n + 1) → ℂ) :=
  (unstableLocus n c)ᶜ

/-- `𝔾_m`-equivariant polynomials of weight `w ∈ ℤ`: polynomials `f ∈ ℂ[x₀, …, xₙ]`
satisfying `f(t · y) = t^w f(y)` for all `t ∈ ℂˣ` and `y ∈ 𝔸^{n+1}`. -/
def equivariantPoly (n : ℕ) (w : ℤ) : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) where
  carrier := {f | ∀ (t : ℂˣ) (y : Fin (n + 1) → ℂ),
    MvPolynomial.eval (gmAction n t y) f = (t : ℂ) ^ w * MvPolynomial.eval y f}
  add_mem' := by
    intro f g hf hg t y
    simp only [Set.mem_ofPred_eq, map_add] at hf hg ⊢
    rw [hf t y, hg t y, mul_add]
  zero_mem' := by
    intro t y
    simp
  smul_mem' := by
    intro r f hf t y
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C] at hf ⊢
    rw [hf t y]
    ring

/-- Classical Mumford GIT semistable locus defined by non-vanishing of `𝔾_m`-invariant
sections of positive tensor powers `L(χ_c)^{⊗ m}` (`m ≥ 1`). -/
def semistableBySections (n : ℕ) (c : ℤ) : Set (Fin (n + 1) → ℂ) :=
  {x | ∃ (m : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ),
    0 < m ∧ f ∈ equivariantPoly n ((m : ℤ) * c) ∧ MvPolynomial.eval x f ≠ 0}

/-- The induced `λ_a`-action on the normal space `N_{{0}/𝔸^{n+1}} ≅ T_0 𝔸^{n+1} ≅ ℂ^{n+1}`. -/
noncomputable def normalActionMap (n : ℕ) (a : ℤ) (t : ℂˣ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  ((t : ℂ) ^ a) • LinearMap.id

/-- The Koszul differential `d_x` on `⋀^• ℂ^{n+1}` (basis indexed by `S ⊆ Fin (n + 1)`),
contracting with `x ∈ 𝔸^{n+1}`:
`d_x(e_S) = ∑_{i ∈ S} (-1)^{|{j ∈ S | j < i}|} x_i e_{S \ {i}}`. -/
def koszulDiff (n : ℕ) (x : Fin (n + 1) → ℂ) :
    (Finset (Fin (n + 1)) → ℂ) →ₗ[ℂ] (Finset (Fin (n + 1)) → ℂ) where
  toFun v S := ∑ i : Fin (n + 1),
    if i ∈ S then 0
    else ((-1 : ℂ) ^ (S.filter (· < i)).card) * x i * v (insert i S)
  map_add' v w := by
    ext S
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' r v := by
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

theorem main :
    ∀ n : ℕ,
    (∀ a : ℤ, a ≠ 0 → fixedLocus n a = {0}) ∧
    (∀ (a c : ℤ) (z : Fin (n + 1) → ℂ) (w : ℤ), HasFiberWeight n a c z w ↔ w = a * c) ∧
    (∀ a : ℤ, 0 < a → contractingLocus n a 0 = Set.univ) ∧
    (∀ a : ℤ, a < 0 → contractingLocus n a 0 = {0}) ∧
    (hilbertMumfordSlope 1 1 = -1 ∧
      hilbertMumfordSlope (-1) 1 = 1 ∧
      (∀ a : ℤ, a ≠ 0 → hilbertMumfordSlope a 1 ≤ hilbertMumfordSlope (-1) 1) ∧
      unstableLocus n 1 = {0} ∧
      semistableLocus n 1 = ({0} : Set (Fin (n + 1) → ℂ))ᶜ ∧
      semistableBySections n 1 = semistableLocus n 1) ∧
    (hilbertMumfordSlope 1 (-1) = 1 ∧
      hilbertMumfordSlope (-1) (-1) = -1 ∧
      (∀ a : ℤ, a ≠ 0 → hilbertMumfordSlope a (-1) ≤ hilbertMumfordSlope 1 (-1)) ∧
      unstableLocus n (-1) = Set.univ ∧
      semistableLocus n (-1) = ∅ ∧
      semistableBySections n (-1) = semistableLocus n (-1)) ∧
    (∀ t : ℂˣ, LinearMap.det (normalActionMap n (-1) t) = (t : ℂ) ^ (-(n + 1 : ℤ))) ∧
    (Finset.Ico (0 : ℤ) (n + 1) = Finset.Icc (0 : ℤ) n ∧
      (Finset.Ico (0 : ℤ) (n + 1)).card = n + 1) ∧
    ((∀ x : Fin (n + 1) → ℂ, (koszulDiff n x).comp (koszulDiff n x) = 0) ∧
      (∀ x ∈ semistableLocus n 1,
        ∃ h : (Finset (Fin (n + 1)) → ℂ) →ₗ[ℂ] (Finset (Fin (n + 1)) → ℂ),
          (koszulDiff n x).comp h + h.comp (koszulDiff n x) = LinearMap.id) ∧
      koszulDiff n 0 = 0) ∧
    (∀ i j : Fin (n + 1),
      (i < j → equivariantPoly n ((i : ℤ) - j) = ⊥) ∧
      (i = j → Module.finrank ℂ (equivariantPoly n ((i : ℤ) - j)) = 1) ∧
      (j ≤ i → Module.finrank ℂ (equivariantPoly n ((i : ℤ) - j)) =
        Nat.choose (i.1 - j.1 + n) n)) := by
  sorry

end OMA.S_mo_511241
