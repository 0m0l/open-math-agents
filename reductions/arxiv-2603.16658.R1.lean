import OMAStatements.S_arxiv_2603_16658

/-!
Acevedo, Cortez et Jarrín, arXiv:2603.16658, système (10).
La question de Liouville posée avant le théorème 1.3 comprend le cas
classique des équations de Navier–Stokes stationnaires dans tout l'espace.
On isole l'équation scalaire sans source, puis l'équation de quantité de
mouvement une fois la température nulle presque partout.
-/
namespace OMA.R_arxiv_2603_16658_R1

open OMA.S_arxiv_2603_16658 MeasureTheory

/-- Principe de Liouville scalaire en présence d'un champ solénoïdal. -/
def H1 : Prop :=
  ∀ (u : Space → Space) (t : Space → ℝ),
    (∀ i : Fin 3, MemLp (fun x => u x i) 6 volume) → FiniteEnergy t →
    (∀ φ : Space → ℝ, IsTest φ →
      (∫ x, ∑ j, u x j * coordDeriv j φ x) = 0 ∧
      (∫ x, -t x * laplace φ x - ∑ j, t x * u x j * coordDeriv j φ x) = 0) →
    ∀ᵐ x ∂volume, t x = 0

/-- Problème de Liouville pour les équations stationnaires de Navier–Stokes
sans force, dans l'espace d'énergie homogène en dimension trois. -/
def H2 : Prop :=
  ∀ (u : Space → Space) (p : Space → ℝ),
    (∀ i : Fin 3, FiniteEnergy (fun x => u x i)) → LocallyIntegrable p volume →
    (∀ φ : Space → ℝ, IsTest φ →
      (∫ x, ∑ j, u x j * coordDeriv j φ x) = 0 ∧
      ∀ i : Fin 3, (∫ x, -u x i * laplace φ x -
        (∑ j, u x i * u x j * coordDeriv j φ x) - p x * coordDeriv i φ x) = 0) →
    ∀ᵐ x ∂volume, u x = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_16658.main := by
  intro scalar fluid _ _ g u t p _ hu ht hweak
  have hzero := scalar u t (fun i => (hu i).1) ht (fun φ hφ =>
    ⟨(hweak.2 φ hφ).1,(hweak.2 φ hφ).2.1⟩)
  have hvel := fluid u p hu hweak.1 (by
    intro φ hφ
    refine ⟨(hweak.2 φ hφ).1, ?_⟩
    intro i
    rw [(hweak.2 φ hφ).2.2 i]
    calc
      _ = ∫ _ : Space, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hzero] with x hx
        simp [hx]
      _ = 0 := by simp)
  filter_upwards [hvel,hzero] with x hx htx
  exact ⟨hx,htx⟩

/-- Le cas Navier–Stokes est également nécessaire : tout contre-exemple
sans force fournit un contre-exemple au système couplé à gravité nulle. -/
theorem navier_of_liouville (general : type_of% @OMA.S_arxiv_2603_16658.main) : H2 := by
  intro u p hu hp hns
  have hg : GevreyGravity 1 (fun _ => 0) := by
    intro i
    refine ⟨fun _ => 0, integrable_zero _ _ _, ?_, ?_⟩
    · simpa using (MemLp.zero (E := ℂ) (μ := (volume : Measure Space)) (p := 2))
    · simp
  have ht : FiniteEnergy (fun _ => (0 : ℝ)) := by
    refine ⟨MemLp.zero, fun i => ⟨fun _ => 0, MemLp.zero, ?_⟩⟩
    simp
  have hw : WeakSolution (fun _ => 0) u (fun _ => 0) p := by
    refine ⟨hp, ?_⟩
    intro φ hφ
    obtain ⟨div,momentum⟩ := hns φ hφ
    refine ⟨div,by simp,?_⟩
    simpa using momentum
  filter_upwards [general 1 zero_lt_one _ _ _ _ hg hu ht hw] with x hx
  exact hx.1
end OMA.R_arxiv_2603_16658_R1
