import OMAReductions.R_mo_3332_R2

/-!
# Reduction of MathOverflow #3332 (`R2.H2`): Unique-Fixed-Point Discharge & Surjectivity Split

Unconditionally discharges all commuting pairs `(f, g)` on the closed unit disk `D ⊆ ℝ²` in which
either `f` or `g` has a unique fixed point (covering all constant maps and all strict contractions)
or `f = g`, and splits the remaining non-conjugate-nonexpansive pairs into:
- `H1`: at least one of `f, g` is surjective (`Function.Surjective f ∨ Function.Surjective g`);
- `H2`: neither `f` nor `g` is surjective (`¬ Function.Surjective f ∧ ¬ Function.Surjective g`).
-/

namespace OMA.R_mo_3332_R2_H2_R1

private lemma coincidence_of_unique_fixed_left {X : Type*} {f g : X → X}
    (hcomm : f ∘ g = g ∘ f) (hu : ∃! x, f x = x) : ∃ x, f x = g x := by
  obtain ⟨x, hfx, huniq⟩ := hu
  have hfg : f (g x) = g x := by
    have h := congr_fun hcomm x
    simp only [Function.comp_apply] at h
    rw [h, hfx]
  have hgx : g x = x := huniq (g x) hfg
  exact ⟨x, hfx.trans hgx.symm⟩

private lemma coincidence_of_unique_fixed_right {X : Type*} {f g : X → X}
    (hcomm : f ∘ g = g ∘ f) (hu : ∃! x, g x = x) : ∃ x, f x = g x := by
  obtain ⟨x, hgx, huniq⟩ := hu
  have hgf : g (f x) = f x := by
    have h := congr_fun hcomm x
    simp only [Function.comp_apply] at h
    rw [← h, hgx]
  have hfx : f x = x := huniq (f x) hgf
  exact ⟨x, hfx.trans hgx.symm⟩

/-- Commuting non-conjugate-nonexpansive distinct disk maps with no unique fixed point, at least
one of which is surjective. -/
def H1 : Prop :=
  ∀ f g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Continuous f → Continuous g → f ∘ g = g ∘ f → f ≠ g →
      (¬ ∃! x, f x = x) → (¬ ∃! x, g x = x) →
      (Function.Surjective f ∨ Function.Surjective g) →
      (∀ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ¬ (LipschitzWith 1 (⇑φ ∘ f ∘ ⇑φ.symm) ∧ LipschitzWith 1 (⇑φ ∘ g ∘ ⇑φ.symm))) →
      ∃ x, f x = g x

/-- Commuting non-conjugate-nonexpansive distinct disk maps with no unique fixed point, neither of
which is surjective. -/
def H2 : Prop :=
  ∀ f g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Continuous f → Continuous g → f ∘ g = g ∘ f → f ≠ g →
      (¬ ∃! x, f x = x) → (¬ ∃! x, g x = x) →
      ¬ Function.Surjective f → ¬ Function.Surjective g →
      (∀ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ¬ (LipschitzWith 1 (⇑φ ∘ f ∘ ⇑φ.symm) ∧ LipschitzWith 1 (⇑φ ∘ g ∘ ⇑φ.symm))) →
      ∃ x, f x = g x

theorem main : H1 → H2 → OMA.R_mo_3332_R2.H2 := by
  intro h1 h2 f g hf hg hcomm hnonconj
  by_cases hfg : f = g
  · subst hfg
    exact ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩, rfl⟩
  · by_cases huf : ∃! x, f x = x
    · exact coincidence_of_unique_fixed_left hcomm huf
    · by_cases hug : ∃! x, g x = x
      · exact coincidence_of_unique_fixed_right hcomm hug
      · by_cases hsurj : Function.Surjective f ∨ Function.Surjective g
        · exact h1 f g hf hg hcomm hfg huf hug hsurj hnonconj
        · push Not at hsurj
          exact h2 f g hf hg hcomm hfg huf hug hsurj.1 hsurj.2 hnonconj

end OMA.R_mo_3332_R2_H2_R1
