import Mathlib

/-!
# Closed ideals of smooth real-valued functions

Source: https://mathoverflow.net/questions/197819

The first assertion derives the one-dimensional description from the stated
Whitney spectral theorem. The closed sets are indexed by derivative order.
The second assertion addresses the literal claim with a single closed set and
a uniform order. The third disproves the coordinate-jet characterization on
the plane, even if arbitrary families of coordinate jets are allowed.
-/

namespace OMA.S_mo_197819

open scoped Topology ContDiff BigOperators

noncomputable section

def smoothSubring (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subring (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : E => (0 : ℝ)) from contDiff_const
  one_mem' := show ContDiff ℝ ∞ (fun _ : E => (1 : ℝ)) from contDiff_const
  add_mem' {f _g} hf hg := ContDiff.add (show ContDiff ℝ ∞ f from hf) hg
  mul_mem' {f _g} hf hg := ContDiff.mul (show ContDiff ℝ ∞ f from hf) hg
  neg_mem' {f} hf := ContDiff.neg (show ContDiff ℝ ∞ f from hf)

abbrev Smooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ := ↥(smoothSubring E)

section SmoothTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : CoeFun (Smooth E) (fun _ => E → ℝ) := ⟨Subtype.val⟩

abbrev jetMap (n : ℕ) (f : Smooth E) :
    C(E, ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) :=
  ⟨iteratedFDeriv ℝ n (f : E → ℝ),
    (show ContDiff ℝ ∞ (f : E → ℝ) from f.property).continuous_iteratedFDeriv (mod_cast le_top)⟩

/-- The compact-open topology on every derivative gives the weak Whitney topology. -/
noncomputable instance : TopologicalSpace (Smooth E) :=
  ⨅ n : ℕ, TopologicalSpace.induced (jetMap (E := E) n) inferInstance

def firstVanishing (p v : E) : Ideal (Smooth E) where
  carrier := {f | f p = 0 ∧ fderiv ℝ (f : E → ℝ) p v = 0}
  zero_mem' := by
    change (0 : ℝ) = 0 ∧ fderiv ℝ (fun _ : E => (0 : ℝ)) p v = 0
    simp
  add_mem' {f g} hf hg := by
    change f p = 0 ∧ _ at hf
    change g p = 0 ∧ _ at hg
    change f p + g p = 0 ∧ fderiv ℝ ((f : E → ℝ) + (g : E → ℝ)) p v = 0
    have hf' : DifferentiableAt ℝ (f : E → ℝ) p :=
      (show ContDiff ℝ ∞ (f : E → ℝ) from f.property).differentiable (by simp) p
    have hg' : DifferentiableAt ℝ (g : E → ℝ) p :=
      (show ContDiff ℝ ∞ (g : E → ℝ) from g.property).differentiable (by simp) p
    rw [fderiv_add hf' hg']
    simp [hf.1, hg.1, hf.2, hg.2]
  smul_mem' f g hg := by
    change g p = 0 ∧ _ at hg
    change f p * g p = 0 ∧ fderiv ℝ ((f : E → ℝ) * (g : E → ℝ)) p v = 0
    have hf' : DifferentiableAt ℝ (f : E → ℝ) p :=
      (show ContDiff ℝ ∞ (f : E → ℝ) from f.property).differentiable (by simp) p
    have hg' : DifferentiableAt ℝ (g : E → ℝ) p :=
      (show ContDiff ℝ ∞ (g : E → ℝ) from g.property).differentiable (by simp) p
    rw [fderiv_mul hf' hg']
    simp [hg.1, hg.2]

end SmoothTopology

def derivative (n : ℕ) (f : Smooth ℝ) (p : ℝ) : ℝ := iteratedDeriv n (f : ℝ → ℝ) p

def vanishingSet (I : Ideal (Smooth ℝ)) (n : ℕ) : Set ℝ :=
  {p | ∀ f ∈ I, ∀ i ≤ n, derivative i f p = 0}

/-- The one-dimensional specialization of Whitney's spectral theorem as given in the question. -/
def Whitney : Prop :=
  ∀ (I : Ideal (Smooth ℝ)) (f : Smooth ℝ),
    f ∈ closure (I : Set (Smooth ℝ)) ↔
      ∀ (p : ℝ) (n : ℕ), ∃ g ∈ I, ∀ i ≤ n, derivative i f p = derivative i g p

/-- The order and sequence of coordinate vectors specify a mixed coordinate derivative. -/
def coordinateJet (j : Σ n : ℕ, (Fin n → Fin 2)) (f : Smooth (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ j.1 (f : ℝ × ℝ → ℝ) p
    (fun i => if j.2 i = 0 then (1, 0) else (0, 1))

theorem main :
    (Whitney → ∀ I : Ideal (Smooth ℝ), IsClosed (I : Set (Smooth ℝ)) →
      (∀ n, IsClosed (vanishingSet I n)) ∧
        ∀ f : Smooth ℝ, f ∈ I ↔
          ∀ n p, p ∈ vanishingSet I n → ∀ i ≤ n, derivative i f p = 0) ∧
    (∃ I : Ideal (Smooth ℝ), IsClosed (I : Set (Smooth ℝ)) ∧
      ∀ (X : Set ℝ) (n : ℕ),
        ¬ ∀ f : Smooth ℝ, f ∈ I ↔ ∀ p ∈ X, ∀ i ≤ n, derivative i f p = 0) ∧
    (∃ I : Ideal (Smooth (ℝ × ℝ)), IsClosed (I : Set (Smooth (ℝ × ℝ))) ∧
      ∀ S : Set ((ℝ × ℝ) × (Σ n : ℕ, (Fin n → Fin 2))),
        ¬ ∀ f : Smooth (ℝ × ℝ), f ∈ I ↔ ∀ pj ∈ S, coordinateJet pj.2 f pj.1 = 0) := by
  sorry

end

end OMA.S_mo_197819
