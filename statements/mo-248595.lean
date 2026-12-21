import Mathlib

/-!
# Kahler differentials of the smooth functions on a compact manifold are not the 1-forms
Source: https://mathoverflow.net/questions/248595

Let `M` be a compact manifold and `A = C^infty(M)`. The asker notes that the canonical surjection
`Omega_{A/R} -> T^*(M)` is not injective for `M = R` (the relation `d(e^x) = e^x dx` fails in
`Omega_{A/R}`), and asks whether it becomes an isomorphism when `M` is compact.

Answer: no, already for the circle `M = R/Z`. Here `A` is the algebra of smooth `1`-periodic
functions `R -> R`, which is `C^infty(R/Z)`. The claim: there are `f, F, G` in `A` and a smooth
`g : R -> R` with `F = g o f`, `G = g' o f` such that `d F != G * d f` in the module of Kahler
differentials `Omega_{A/R}`. In `T^*(R/Z)` the chain rule gives `d F = G * d f`, so the kernel of
`Omega_{A/R} -> T^*(R/Z)` is nonzero and the map is not an isomorphism.
-/

namespace OMA.S_mo_248595

/-- The algebra `C^infty(R/Z)` of smooth `1`-periodic real functions. -/
def A : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ Function.Periodic f 1}
  mul_mem' := fun {a b} ha hb => ⟨ha.1.mul hb.1, fun x => by
    show a (x + 1) * b (x + 1) = a x * b x
    rw [ha.2 x, hb.2 x]⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun x => by
    show a (x + 1) + b (x + 1) = a x + b x
    rw [ha.2 x, hb.2 x]⟩
  algebraMap_mem' := fun r => ⟨contDiff_const, fun _ => rfl⟩

theorem main : ∃ (f F G : A) (g : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
    (∀ t, (F : ℝ → ℝ) t = g ((f : ℝ → ℝ) t)) ∧ (∀ t, (G : ℝ → ℝ) t = deriv g ((f : ℝ → ℝ) t)) ∧
    KaehlerDifferential.D ℝ A F ≠ G • KaehlerDifferential.D ℝ A f := by
  sorry

end OMA.S_mo_248595
