import Mathlib

/-!
# If an atom can hold m electrons in Thomas-Fermi-Dirac-von Weizsäcker theory, can it hold every smaller number?

Source: https://arxiv.org/abs/1910.02104
Problem: https://lefttosolve.com/p/tfdw-atom-existence-masses-interval
Credit: @nlhoahiep

Question, as the source states it: "Fix a nuclear charge Z>0 and constants c_TF,c_D>0. For u∈H¹(ℝ³), u≥0, let ρ=u² and
E(u)=∫(|∇u|²+c_TF ρ^{5/3}−c_D ρ^{4/3}−(Z/|x|)ρ)dx+½∬ρ(x)ρ(y)/|x−y| dx dy, and for m>0 let
I(m)=inf{E(u):∫u²=m}. Let M be the set of m>0 for which I(m) is attained. It is known that
(0,Z]⊂M and that M is bounded. Question. Is M an interval for all Z,c_TF,c_D>0?"

Conventions:
* `H¹(ℝ³)` is defined by weak derivatives: `f ∈ L²` and there are `g_a ∈ L²` (`a = 1, 2, 3`) with
  `∫ f ∂_a φ = -∫ g_a φ` for every real `C¹` test function `φ` of compact support. The weak
  gradient is unique a.e., so `∫ |∇f|² = ∑_a ∫ |g_a|²` is well defined; it is written as the
  infimum (`sInf`) over all weak gradients, all of which give the same value.
* `u : E3 → ℝ` is nonnegative with `u ∈ H¹` (as a complex function). `m ∈ M` means some admissible
  `u` with `∫ u² = m` has `E(u) ≤ E(v)` for every admissible `v` with `∫ v² = m`.
* Since `(0, Z] ⊆ M`, `M` is an interval exactly when `m₂ ∈ M` and `0 < m₁ ≤ m₂` imply `m₁ ∈ M`.

`main` states the positive answer. Its negation (parameters and `m₁ < m₂` with `m₂ ∈ M`,
`m₁ ∉ M`) disproves it.
-/

namespace OMA.S_tfdw_atom_existence_masses_interval

open BigOperators MeasureTheory

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `g` is a weak gradient of `f`: `∫ f ∂_a φ = -∫ g_a φ` for all `C¹` test functions `φ`. -/
def IsWeakGrad (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a : Fin 3,
    ∫ x, f x * (fderiv ℝ φ x (EuclideanSpace.single a 1) : ℂ) = -∫ x, g a x * (φ x : ℂ)

/-- `f ∈ H¹(ℝ³)`. -/
def H1 (f : E3 → ℂ) : Prop :=
  MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g

/-- `∫ |∇f|²` for `f ∈ H¹(ℝ³)`. -/
noncomputable def dirichlet (f : E3 → ℂ) : ℝ :=
  sInf {e | ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g ∧
    e = ∑ a, ∫ x, ‖g a x‖ ^ 2}

/-- The `L²` inner product `⟨f, g⟩ = ∫ conj f · g`. -/
noncomputable def inner2 (f g : E3 → ℂ) : ℂ :=
  ∫ x, star (f x) * g x

/-- `u` is an admissible TFDW function: nonnegative and in `H¹`. -/
def Admissible (u : E3 → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ H1 (fun x => (u x : ℂ))

/-- The TFDW energy of `u` (with `ρ = u²`). -/
noncomputable def tfdw (Z cTF cD : ℝ) (u : E3 → ℝ) : ℝ :=
  dirichlet (fun x => (u x : ℂ)) +
    (∫ x, (cTF * (u x ^ 2) ^ (5 / 3 : ℝ) - cD * (u x ^ 2) ^ (4 / 3 : ℝ) - Z / ‖x‖ * u x ^ 2)) +
    (1 / 2 : ℝ) * ∫ x, ∫ y, u x ^ 2 * u y ^ 2 / dist x y

/-- `m ∈ M`: the infimum `I(m)` is attained. -/
def Attained (Z cTF cD m : ℝ) : Prop :=
  ∃ u, Admissible u ∧ ∫ x, u x ^ 2 = m ∧
    ∀ v, Admissible v → ∫ x, v x ^ 2 = m → tfdw Z cTF cD u ≤ tfdw Z cTF cD v

/-- The set of masses with a TFDW minimiser is an interval. -/
theorem main :
    ∀ Z cTF cD : ℝ, 0 < Z → 0 < cTF → 0 < cD → ∀ m₁ m₂ : ℝ, 0 < m₁ → m₁ ≤ m₂ →
      Attained Z cTF cD m₂ → Attained Z cTF cD m₁ := by
  sorry

end OMA.S_tfdw_atom_existence_masses_interval
