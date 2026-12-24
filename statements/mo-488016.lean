import Mathlib
noncomputable section
namespace OMA.S_mo_488016
open MeasureTheory Laplacian
open scoped InnerProductSpace lp ComplexConjugate

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev H := Lp ℂ 2 (volume : Measure X)
abbrev OneBody := H →ₗ.[ℂ] H
def weakH (a Z : ℝ) (u v : H) : Prop :=
  ∀ φ : X → ℂ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    (∫ x, conj (φ x) * v x) =
    ∫ x, conj (-(a : ℂ) * (Δ φ) x - (Z : ℂ) / ‖x‖ * φ x) * u x

abbrev Occ (I : Type) := I →₀ ℕ
abbrev Fock (I : Type) := ℓ²(Occ I, ℂ)
abbrev Core (I : Type) := Occ I →₀ ℂ
variable {I : Type} [DecidableEq I]
def e (i : I) : Occ I := Finsupp.single i 1
def w (k : ℕ) : ℂ := (Real.sqrt k : ℂ)
def ann (i : I) (f : Occ I → ℂ) (n : Occ I) := w (n i + 1) * f (n + e i)
def cre (i : I) (f : Occ I → ℂ) (n : Occ I) := w (n i) * f (n - e i)
def ket (n : Occ I) : Core I := Finsupp.single n 1

/-- Bosonic occupation representation on the span of all number states.
The supports restrict only a matrix element, with no mode or particle cutoff. -/
def Occupation (T : OneBody) (b : HilbertBasis I ℂ H) (hb : ∀ i, b i ∈ T.domain)
    (B : Core I →ₗ[ℂ] Fock I) : Prop :=
  (∀ i j : I, ∀ (f : Occ I → ℂ) n,
    (ann i (cre j f) n - cre j (ann i f) n = if i = j then f n else 0) ∧
    ann i (ann j f) n = ann j (ann i f) n ∧
    cre i (cre j f) n = cre j (cre i f) n) ∧
  (∀ n m : Occ I, B (ket n) m =
    ∑ j ∈ n.support, ∑ i ∈ m.support,
      ⟪b i, T ⟨b j, hb j⟩⟫_ℂ * cre i (ann j (ket n)) m) ∧
  (∀ i j, B (ket (e j)) (e i) = ⟪b i, T ⟨b j, hb j⟩⟫_ℂ) ∧
  (∀ n m, B (ket n) m = conj (B (ket m) n))

/-- No spectral hypothesis. In particular the one-particle block recovers
the weak Coulomb equation for any given self-adjoint Coulomb realization. -/
theorem main : ∀ T : OneBody, IsSelfAdjoint T →
    ∃ (I : Type) (_ : DecidableEq I) (b : HilbertBasis I ℂ H)
      (hb : ∀ i, b i ∈ T.domain) (B : Core I →ₗ[ℂ] Fock I),
      Occupation T b hb B ∧
      (Submodule.span ℂ (Set.range fun j =>
        (b j, ∑' i, B (ket (e j)) (e i) • b i))).topologicalClosure = T.graph ∧
      ∀ a Z : ℝ, 0 < a → 0 < Z → (∀ u : T.domain, weakH a Z u.val (T u)) →
      ∀ j, weakH a Z (b j) (∑' i, B (ket (e j)) (e i) • b i) := by sorry

end OMA.S_mo_488016
