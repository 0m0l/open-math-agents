import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_319944

abbrev Coordinates (n : ℕ) := Fin n → ℝ
abbrev Cube (n : ℕ) := Fin n → Set.Icc (0 : ℝ) 1
abbrev Jet (n : ℕ) := C(Cube n, ℂ) × (Fin n → C(Cube n, ℂ))

def cubeSet (n : ℕ) : Set (Coordinates n) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

def toCube {n : ℕ} (x : Coordinates n) (hx : x ∈ cubeSet n) : Cube n :=
  fun i => ⟨x i, hx i⟩

/-- Values off the cube are irrelevant to differentiation within the cube. -/
noncomputable def extension {n : ℕ} (f : C(Cube n, ℂ)) (x : Coordinates n) : ℂ := by
  classical
  exact if h : x ∈ cubeSet n then f (toCube x h) else 0

/-- The real differential associated with the vector of complex partial derivatives. -/
noncomputable def differential {n : ℕ} (p : Fin n → ℂ) : Coordinates n →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i : Coordinates n →L[ℝ] ℝ).smulRight (p i)

def IsJet {n : ℕ} (a : Jet n) : Prop :=
  ∀ (x : Coordinates n) (hx : x ∈ cubeSet n),
    HasFDerivWithinAt (extension a.1) (differential fun i => a.2 i (toCube x hx)) (cubeSet n) x

/-- The C¹ space embeds as the graph of the continuous partial derivatives.
The ambient product norm is the maximum of the supremum norms in the question. -/
noncomputable def COne (n : ℕ) : Submodule ℂ (Jet n) where
  carrier := {a | IsJet a}
  zero_mem' := by
    intro x hx
    have h := (hasFDerivWithinAt_zero (𝕜 := ℝ) (F := ℂ) x (cubeSet n)).congr
      (f₁ := extension (0 : C(Cube n, ℂ))) (by intro y hy; simp [extension, hy])
      (by simp [extension, hx])
    simpa [differential] using h
  add_mem' := by
    intro a b ha hb x hx
    have h := (ha x hx).add (hb x hx)
    have hdiff : differential (fun i => (a + b).2 i (toCube x hx)) =
        differential (fun i => a.2 i (toCube x hx)) +
        differential (fun i => b.2 i (toCube x hx)) := by
      ext z
      simp [differential, smul_add, Finset.sum_add_distrib]
    rw [hdiff]
    apply h.congr
    · intro y hy
      simp [extension, hy]
    · simp [extension, hx]
  smul_mem' := by
    intro c a ha x hx
    have h := (ha x hx).const_smul c
    have hdiff : differential (fun i => (c • a).2 i (toCube x hx)) =
        c • differential (fun i => a.2 i (toCube x hx)) := by
      ext z
      simp [differential, Finset.smul_sum, mul_left_comm]
    rw [hdiff]
    apply h.congr
    · intro y hy
      simp [extension, hy]
    · simp [extension, hx]

abbrev Dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  X →L[ℂ] ℂ

/-- A weak-star convergent sequence in the dual must converge weakly to the same limit. -/
def IsGrothendieck (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ (a : ℕ → Dual X) (b : Dual X),
    (∀ x : X, Tendsto (fun n => a n x) atTop (𝓝 (b x))) →
    ∀ x : Dual (Dual X), Tendsto (fun n => x (a n)) atTop (𝓝 (x b))

/-- MathOverflow 319944. Is the bidual of C¹ on every finite-dimensional
unit cube a Grothendieck space? -/
theorem main :
    ∀ n : ℕ, IsGrothendieck (Dual (Dual (COne n))) := by
  sorry

end OMA.S_mo_319944
