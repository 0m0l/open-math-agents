import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
Source: https://mathoverflow.net/questions/462312
Credit: @Kay0k1

Explicit Lorentz restriction in the Wigner induced model. Write N for
translations, L for the Lorentz group or its cover, H for the little
group, χ for the inverse momentum character, σ for the little-group
representation. The semidirect product law is (n,l)(m,h)=(n+l•m,lh).
The two spaces below are right-covariant functions before completion.

Restriction to (0,l) identifies induction from N semidirect H with
induction from H to L after forgetting translations. We give the inverse,
intertwine the left L translations, and preserve the squared norm integral
over any common orbit parametrization, even with different representatives
on the two sides. This is the induction formula, not a decomposition into
principal and complementary series. No classification theorem, construction
of orbit measures or Hilbert completion is used.
-/

namespace OMA.S_mo_462312

open MeasureTheory

variable {N L V : Type} [AddCommGroup N] [Group L] [DistribMulAction L N]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

def wigner (H : Subgroup L) (χ : N → ℂ) (σ : H →* Module.End ℂ V) :
    Submodule ℂ (N → L → V) where
  carrier := {F | ∀ n l m (h : H), F (n + l • m) (l * h) = χ m • σ h⁻¹ (F n l)}
  zero_mem' := by simp
  add_mem' := by
    intro F G hF hG n l m h
    simp only [Pi.add_apply, hF n l m h, hG n l m h, map_add, smul_add]
  smul_mem' := by
    intro c F hF n l m h
    simp only [Pi.smul_apply, hF n l m h, map_smul]
    exact smul_comm _ _ _

def lorentz (H : Subgroup L) (σ : H →* Module.End ℂ V) : Submodule ℂ (L → V) where
  carrier := {f | ∀ l (h : H), f (l * h) = σ h⁻¹ (f l)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg l h
    simp only [Pi.add_apply, hf l h, hg l h, map_add]
  smul_mem' := by
    intro c f hf l h
    simp only [Pi.smul_apply, hf l h, map_smul]

theorem main :
    ∀ (N L V : Type) [AddCommGroup N] [Group L] [DistribMulAction L N]
      [NormedAddCommGroup V] [NormedSpace ℂ V]
      (H : Subgroup L) (χ : N → ℂ) (σ : H →* Module.End ℂ V),
      χ 0 = 1 → (∀ n m, χ (n + m) = χ n * χ m) →
      (∀ n, ‖χ n‖ = 1) → (∀ (h : H) n, χ ((h : L) • n) = χ n) →
      (∀ h v, ‖σ h v‖ = ‖v‖) →
      ∃ T : wigner H χ σ ≃ₗ[ℂ] lorentz H σ,
        (∀ F l, (T F).val l = F.val 0 l) ∧
        (∀ f n l, (T.symm f).val n l = χ (l⁻¹ • n) • f.val l) ∧
        (∀ (a : L) (F : wigner H χ σ), ∃ G : wigner H χ σ,
          (∀ n l, G.val n l = F.val (a⁻¹ • n) (a⁻¹ * l)) ∧
          ∀ l, (T G).val l = (T F).val (a⁻¹ * l)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (s : Ω → L)
          (b : Ω → N) (k : Ω → H) (F : wigner H χ σ),
          (∫⁻ x, ENNReal.ofReal (‖F.val (b x) (s x * k x)‖ ^ 2) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (‖(T F).val (s x)‖ ^ 2) ∂μ := by
  sorry

end OMA.S_mo_462312
