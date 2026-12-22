import Mathlib

namespace OMA.S_mo_279686

noncomputable section

structure ClosedDenseOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  dom : Submodule ℂ X
  toFun : dom →ₗ[ℂ] X
  dense : Dense (dom : Set X)
  closed : IsClosed {p : X × X | ∃ hx : p.1 ∈ dom, toFun ⟨p.1, hx⟩ = p.2}

def dualDom {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : ClosedDenseOp X) : Submodule ℂ (StrongDual ℂ X) where
  carrier := {f | ∃ g : StrongDual ℂ X, ∀ x : A.dom, g x.1 = f (A.toFun x)}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨g₁ + g₂, fun x => by simp [hg₁ x, hg₂ x]⟩
  smul_mem' := fun c _ ⟨g, hg⟩ => ⟨c • g, fun x => by simp [hg x]⟩

def dualFun {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : ClosedDenseOp X) : dualDom A →ₗ[ℂ] StrongDual ℂ X where
  toFun f := Classical.choose f.2
  map_add' f₁ f₂ := by
    have h1 := Classical.choose_spec f₁.2
    have h2 := Classical.choose_spec f₂.2
    have h12 := Classical.choose_spec (f₁ + f₂).2
    ext x
    exact congrFun (Continuous.ext_on A.dense
      (ContinuousLinearMap.continuous (Classical.choose (f₁ + f₂).2))
      (ContinuousLinearMap.continuous (Classical.choose f₁.2 + Classical.choose f₂.2))
      fun y hy => (h12 ⟨y, hy⟩).trans (by
        change (f₁.1 + f₂.1) (A.toFun ⟨y, hy⟩) = _
        simp [← h1 ⟨y, hy⟩, ← h2 ⟨y, hy⟩])) x
  map_smul' c f := by
    have h1 := Classical.choose_spec f.2
    have hc := Classical.choose_spec (c • f).2
    ext x
    exact congrFun (Continuous.ext_on A.dense
      (ContinuousLinearMap.continuous (Classical.choose (c • f).2))
      (ContinuousLinearMap.continuous (c • Classical.choose f.2))
      fun y hy => (hc ⟨y, hy⟩).trans (by
        change (c • f.1) (A.toFun ⟨y, hy⟩) = _
        simp [← h1 ⟨y, hy⟩])) x

def inResolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Submodule ℂ E) (T : D →ₗ[ℂ] E) (lam : ℂ) : Prop :=
  ∃ R : E →L[ℂ] E,
    (∀ x : D, R (T x - lam • x.1) = x.1) ∧
    (∀ y : E, ∃ hy : R y ∈ D, T ⟨R y, hy⟩ - lam • R y = y)

def opSpectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Submodule ℂ E) (T : D →ₗ[ℂ] E) : Set ℂ :=
  {lam : ℂ | ¬ inResolvent D T lam}

theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (A : ClosedDenseOp X),
      opSpectrum A.dom A.toFun = opSpectrum (dualDom A) (dualFun A) := by
  sorry

end

end OMA.S_mo_279686
