import Mathlib

/-!
Source: https://mathoverflow.net/questions/179701
Credit: @kent234535
-/

namespace OMA.S_mo_179701

abbrev R3 : Type := Fin 3 → ℝ
abbrev C3 : Type := Fin 3 → ℂ

def crossC (u v : C3) : C3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def dotC (u v : C3) : ℂ :=
  ∑ i : Fin 3, u i * v i

def toC3 (v : R3) : C3 :=
  fun i => (v i : ℂ)

def conjC3 (v : C3) : C3 :=
  fun i => star (v i)

noncomputable def partDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : R3 → E) (x : R3) : E :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def curlC (F : R3 → C3) (x : R3) : C3 :=
  ![partDeriv 1 F x 2 - partDeriv 2 F x 1,
    partDeriv 2 F x 0 - partDeriv 0 F x 2,
    partDeriv 0 F x 1 - partDeriv 1 F x 0]

noncomputable def divC (F : R3 → C3) (x : R3) : ℂ :=
  ∑ i : Fin 3, partDeriv i F x i

noncomputable def laplacianC (F : R3 → C3) (x : R3) : C3 :=
  fun j => ∑ i : Fin 3, partDeriv i (fun y => partDeriv i F y j) x

def IsPiecewiseSmoothDomain (Ω S : Set R3) (n : R3 → R3) : Prop :=
  IsCompact Ω ∧
  (interior Ω).Nonempty ∧
  Ω = closure (interior Ω) ∧
  SimplyConnectedSpace Ω ∧
  S ⊆ frontier Ω ∧
  IsClosed S ∧
  Dense {x : frontier Ω | (x : R3) ∉ S} ∧
  ∀ x ∈ frontier Ω \ S,
    (∑ i : Fin 3, (n x i) ^ 2 = 1) ∧
    ∃ (U : Set R3) (g : R3 → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiff ℝ 2 g ∧ g x = 0 ∧
      (∃ i : Fin 3, partDeriv i g x ≠ 0) ∧
      Ω ∩ U = {y ∈ U | 0 ≤ g y} ∧
      ∃ c : ℝ, 0 < c ∧ ∀ i : Fin 3, n x i = c * partDeriv i g x

def statement : Prop :=
  ∀ (Ω S : Set R3) (n : R3 → R3) (ω : ℝ) (E B : R3 → C3),
    ω ≠ 0 →
    IsPiecewiseSmoothDomain Ω S n →
    ContDiffOn ℝ 2 E (interior Ω) →
    ContinuousOn E Ω →
    ContDiffOn ℝ 2 B (interior Ω) →
    ContinuousOn B Ω →
    (∀ x ∈ interior Ω,
      curlC B x + (Complex.I * (ω : ℂ)) • E x = 0 ∧
      curlC E x - (Complex.I * (ω : ℂ)) • B x = 0 ∧
      divC B x = 0 ∧
      divC E x = 0 ∧
      laplacianC E x + ((ω ^ 2 : ℝ) : ℂ) • E x = 0 ∧
      laplacianC B x + ((ω ^ 2 : ℝ) : ℂ) • B x = 0) →
    (∀ x ∈ frontier Ω \ S,
      crossC (toC3 (n x)) (E x) = 0 ∧
      dotC (toC3 (n x)) (B x) = 0) →
    (∫ x in Ω, crossC (E x) (conjC3 (B x))) = 0

theorem main : statement := by
  sorry

end OMA.S_mo_179701
