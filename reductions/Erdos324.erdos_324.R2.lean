import FormalConjectures.ErdosProblems.«324»
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Reduction Erdos324.erdos_324.R2 of Erdős Problem 324
-- Credit: @gdroguski

/-!
# Degree-Nine Arithmetic-Progression Reduction of Erdős Problem 324 to Sharp Higher `abc`

Reduces Erdős Problem 324
(`∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ)`)
at explicit degree `9` via `f(X) = (1 + M X)^9`:

- `H1`: **Sharp higher `abc` off a proper homogeneous hypersurface** over number fields
  (`OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc` in `openai/math`, applied at `n = 2, 3`).
- `H2`: **Degree-nine Fermat surface collision finiteness from `SharpHigherAbc`** — under the same
  higher-`abc` premise, all primitive strict positive integer solutions `(x₁, x₂, x₃, x₄)` to
  `x₁^9 + x₂^9 = x₃^9 + x₄^9` satisfy a uniform bound `max x₂ x₄ ≤ B_all` (eliminating 1D curve
  components on `S_9` via double-Eisenstein irreducibility, ultraproduct curve extraction, Wronskian
  and pencil ramification bounds, rational Belyi folding to `n = 2`, and Weak Riemann–Roch).

`main` combines `H1` and `H2` via the progression sieve: choosing `M = B_all + 2`, any collision
`f(a) + f(b) = f(c) + f(d)` (`a < b`, `c < d`) yields `Xᵢ = 1 + M uᵢ` with `g = gcd(X₁, X₂, X₃, X₄)`
coprime to `M` and `M ∣ x₂ - x₁ ≤ B_all`, a contradiction.
-/

namespace OMA.R_Erdos324_erdos_324_R2

open NumberField IsDedekindDomain
open scoped Classical Polynomial

/-- Sharp higher `abc` over number fields off a single homogeneous hypersurface (`P = 1` when
`n = 2`), matching `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc` token-for-token. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n + 1) → E),
          ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (IntermediateField.adjoin F {x : E | ∃ i j, a i / a j = x}) ≤ b →
            Height.logHeight a / Module.finrank ℚ E ≤
              (1 + ε) * ((∑ᶠ v : HeightOneSpectrum (𝓞 E),
                  if ∀ i j, v.valuation E (a i) = v.valuation E (a j) then (0 : ℝ)
                  else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E) +
                (∑ᶠ w : HeightOneSpectrum (𝓞 E),
                  ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm) /
                  Module.finrank ℚ E) +
              C * ((Module.finrank ℚ F : ℝ) ^ u *
                (1 + Real.log |NumberField.discr F| / Module.finrank ℚ F))

/-- From the sharp higher-`abc` premise (`n = 2, 3`), all primitive strict positive integer
solutions to `x₁^9 + x₂^9 = x₃^9 + x₄^9` satisfy a uniform upper bound `max x₂ x₄ ≤ B_all`. -/
def H2 : Prop :=
  (∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n + 1) → E),
          ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (IntermediateField.adjoin F {x : E | ∃ i j, a i / a j = x}) ≤ b →
            Height.logHeight a / Module.finrank ℚ E ≤
              (1 + ε) * ((∑ᶠ v : HeightOneSpectrum (𝓞 E),
                  if ∀ i j, v.valuation E (a i) = v.valuation E (a j) then (0 : ℝ)
                  else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E) +
                (∑ᶠ w : HeightOneSpectrum (𝓞 E),
                  ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm) /
                  Module.finrank ℚ E) +
              C * ((Module.finrank ℚ F : ℝ) ^ u *
                (1 + Real.log |NumberField.discr F| / Module.finrank ℚ F))) →
    ∃ B_all : ℕ, ∀ x₁ x₂ x₃ x₄ : ℕ,
      0 < x₁ ∧ x₁ < x₂ ∧ 0 < x₃ ∧ x₃ < x₄ ∧
        (x₁, x₂) ≠ (x₃, x₄) ∧
        Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ x₄) = 1 ∧
        x₁ ^ 9 + x₂ ^ 9 = x₃ ^ 9 + x₄ ^ 9 →
      max x₂ x₄ ≤ B_all

lemma extract_gcd_primitive_quad (X₁ X₂ X₃ X₄ : ℕ) (hX₁ : 0 < X₁) :
    ∃ g x₁ x₂ x₃ x₄ : ℕ,
      0 < g ∧
      Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ x₄) = 1 ∧
      X₁ = g * x₁ ∧ X₂ = g * x₂ ∧ X₃ = g * x₃ ∧ X₄ = g * x₄ := by
  let g := Nat.gcd (Nat.gcd X₁ X₂) (Nat.gcd X₃ X₄)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hX₁)
  have hl : g ∣ Nat.gcd X₁ X₂ := Nat.gcd_dvd_left _ _
  have hr : g ∣ Nat.gcd X₃ X₄ := Nat.gcd_dvd_right _ _
  obtain ⟨x₁, hx₁⟩ := dvd_trans hl (Nat.gcd_dvd_left X₁ X₂)
  obtain ⟨x₂, hx₂⟩ := dvd_trans hl (Nat.gcd_dvd_right X₁ X₂)
  obtain ⟨x₃, hx₃⟩ := dvd_trans hr (Nat.gcd_dvd_left X₃ X₄)
  obtain ⟨x₄, hx₄⟩ := dvd_trans hr (Nat.gcd_dvd_right X₃ X₄)
  refine ⟨g, x₁, x₂, x₃, x₄, hg, ?_, hx₁, hx₂, hx₃, hx₄⟩
  have hdef : Nat.gcd (Nat.gcd X₁ X₂) (Nat.gcd X₃ X₄) = g := rfl
  rw [hx₁, hx₂, hx₃, hx₄, Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left] at hdef
  exact Nat.eq_of_mul_eq_mul_left hg (hdef.trans (Nat.mul_one g).symm)

lemma progression_deg9_injOn {B_all M : ℕ}
    (hB : ∀ x₁ x₂ x₃ x₄ : ℕ,
      0 < x₁ ∧ x₁ < x₂ ∧ 0 < x₃ ∧ x₃ < x₄ ∧
        (x₁, x₂) ≠ (x₃, x₄) ∧
        Nat.gcd (Nat.gcd x₁ x₂) (Nat.gcd x₃ x₄) = 1 ∧
        x₁ ^ 9 + x₂ ^ 9 = x₃ ^ 9 + x₄ ^ 9 →
      max x₂ x₄ ≤ B_all)
    (hM2 : 2 ≤ M) (hMB : B_all < M) :
    {(a, b) : ℕ × ℕ | a < b}.InjOn
      (fun (a, b) =>
        ((1 + Polynomial.C (M : ℤ) * Polynomial.X : ℤ[X]) ^ 9).eval (a : ℤ) +
          ((1 + Polynomial.C (M : ℤ) * Polynomial.X : ℤ[X]) ^ 9).eval (b : ℤ)) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heval
  change a < b at hab
  change c < d at hcd
  by_contra hne_pair
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X] at heval
  let X₁ : ℕ := 1 + M * a
  let X₂ : ℕ := 1 + M * b
  let X₃ : ℕ := 1 + M * c
  let X₄ : ℕ := 1 + M * d
  have hXsum : X₁ ^ 9 + X₂ ^ 9 = X₃ ^ 9 + X₄ ^ 9 := by
    have hZ : (X₁ : ℤ) ^ 9 + (X₂ : ℤ) ^ 9 = (X₃ : ℤ) ^ 9 + (X₄ : ℤ) ^ 9 := by
      simpa [X₁, X₂, X₃, X₄] using heval
    exact_mod_cast hZ
  have hM_pos : 0 < M := by omega
  have hX₁_pos : 0 < X₁ := by dsimp only [X₁]; omega
  have hX₃_pos : 0 < X₃ := by dsimp only [X₃]; omega
  have hX₁₂ : X₁ < X₂ := by
    dsimp only [X₁, X₂]; have := Nat.mul_lt_mul_of_pos_left hab hM_pos; omega
  have hX₃₄ : X₃ < X₄ := by
    dsimp only [X₃, X₄]; have := Nat.mul_lt_mul_of_pos_left hcd hM_pos; omega
  have hX_ne : (X₁, X₂) ≠ (X₃, X₄) := by
    intro hEq
    obtain ⟨e1, e2⟩ := Prod.mk.inj hEq
    have hac : a = c := Nat.eq_of_mul_eq_mul_left hM_pos (by dsimp only [X₁, X₃] at e1; omega)
    have hbd : b = d := Nat.eq_of_mul_eq_mul_left hM_pos (by dsimp only [X₂, X₄] at e2; omega)
    exact hne_pair (Prod.ext hac hbd)
  obtain ⟨g, x₁, x₂, x₃, x₄, hg, hprim_gcd, e1, e2, e3, e4⟩ :=
    extract_gcd_primitive_quad X₁ X₂ X₃ X₄ hX₁_pos
  have hx₁_pos : 0 < x₁ := Nat.pos_of_mul_pos_left (e1 ▸ hX₁_pos)
  have hx₁₂ : x₁ < x₂ := Nat.lt_of_mul_lt_mul_left (by rw [← e1, ← e2]; exact hX₁₂)
  have hx₃₄ : x₃ < x₄ := Nat.lt_of_mul_lt_mul_left (by rw [← e3, ← e4]; exact hX₃₄)
  have hx_ne : (x₁, x₂) ≠ (x₃, x₄) := by
    rintro hEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact hX_ne (Prod.ext (e1.trans e3.symm) (e2.trans e4.symm))
  have hx_sum : x₁ ^ 9 + x₂ ^ 9 = x₃ ^ 9 + x₄ ^ 9 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 9)
    calc
      g ^ 9 * (x₁ ^ 9 + x₂ ^ 9) = (g * x₁) ^ 9 + (g * x₂) ^ 9 := by ring
      _ = X₁ ^ 9 + X₂ ^ 9 := by rw [← e1, ← e2]
      _ = X₃ ^ 9 + X₄ ^ 9 := hXsum
      _ = (g * x₃) ^ 9 + (g * x₄) ^ 9 := by rw [e3, e4]
      _ = g ^ 9 * (x₃ ^ 9 + x₄ ^ 9) := by ring
  have hx₂_le : x₂ ≤ B_all :=
    (le_max_left x₂ x₄).trans
      (hB x₁ x₂ x₃ x₄ ⟨hx₁_pos, hx₁₂, Nat.pos_of_mul_pos_left (e3 ▸ hX₃_pos),
        hx₃₄, hx_ne, hprim_gcd, hx_sum⟩)
  have hcop_Mg : Nat.Coprime M g := by
    rw [Nat.Coprime]
    let d₀ := Nat.gcd M g
    have hdM : d₀ ∣ M * a := dvd_mul_of_dvd_left (Nat.gcd_dvd_left M g) a
    have hdX₁ : d₀ ∣ 1 + M * a := dvd_trans (Nat.gcd_dvd_right M g) ⟨x₁, e1⟩
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hdM).mp (by rwa [add_comm] at hdX₁))
  have hM_dvd : M ∣ x₂ - x₁ := by
    have hdiff : g * (x₂ - x₁) = M * (b - a) := by
      have h1 : g * (x₂ - x₁) = g * x₂ - g * x₁ := Nat.mul_sub_left_distrib g x₂ x₁
      have h2 : M * (b - a) = M * b - M * a := Nat.mul_sub_left_distrib M b a
      rw [h1, ← e2, ← e1]
      dsimp only [X₂, X₁]
      omega
    exact hcop_Mg.dvd_of_dvd_mul_left ⟨b - a, hdiff⟩
  have hM_le : M ≤ x₂ - x₁ := Nat.le_of_dvd (by omega : 0 < x₂ - x₁) hM_dvd
  omega

theorem main : H1 → H2 → type_of% @Erdos324.erdos_324 := by
  intro h1 h2
  obtain ⟨B_all, hB⟩ := h2 h1
  exact ⟨(1 + Polynomial.C ((B_all + 2 : ℕ) : ℤ) * Polynomial.X) ^ 9,
    progression_deg9_injOn hB (by omega) (by omega)⟩

end OMA.R_Erdos324_erdos_324_R2
