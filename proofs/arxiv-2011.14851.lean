import OMAStatements.S_arxiv_2011_14851
import Mathlib

namespace OMA.P_arxiv_2011_14851

open MeasureTheory OMA.S_arxiv_2011_14851

theorem sq_sum_of_unique {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∑ i, f i) ^ 2 = ∑ i, f i ^ 2 := by
  by_cases hex : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := hex
    have h1 : ∑ k, f k = f i := by
      apply Finset.sum_eq_single i
      · intro b _ hb
        by_contra hne
        exact hb (h b i hne hi)
      · intro hh; exact absurd (Finset.mem_univ i) hh
    have h2 : ∑ k, f k ^ 2 = f i ^ 2 := by
      apply Finset.sum_eq_single i
      · intro b _ hb
        by_contra hne
        exact hb (h b i (fun h0 => hne (by rw [h0]; ring)) hi)
      · intro hh; exact absurd (Finset.mem_univ i) hh
    rw [h1, h2]
  · simp only [not_exists, not_not] at hex
    simp [hex]

theorem diag_null {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    (volume : Measure (Fin m → ℝ)) {x | x i = x j} = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j
  have hs : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i (1 : ℝ) : Fin m → ℝ) ∈ LinearMap.ker L := by
      rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp [L, Pi.single_apply, hij.symm] at hmem
  have h0 := Measure.addHaar_submodule (volume : Measure (Fin m → ℝ)) _ hs
  apply measure_mono_null _ h0
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  show x ∈ LinearMap.ker L
  rw [LinearMap.mem_ker]
  simp [L, hx]

theorem ae_injective (m : ℕ) :
    ∀ᵐ x ∂(volume : Measure (Fin m → ℝ)), Function.Injective x := by
  have : ∀ᵐ x ∂(volume : Measure (Fin m → ℝ)), ∀ i j : Fin m, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun x h => absurd hij h)
    · rw [ae_iff]
      have := diag_null i j hij
      apply measure_mono_null _ this
      intro x hx
      simp only [Set.mem_setOf_eq, not_forall, not_not] at hx ⊢
      exact hx.2
  filter_upwards [this] with x hx
  intro i j hxij
  by_contra hne
  exact hx i j hne hxij

theorem perm_unique {m : ℕ} (x : Fin m → ℝ) (hx : Function.Injective x)
    (σ τ : Equiv.Perm (Fin m)) (hσ : Monotone (x ∘ σ)) (hτ : Monotone (x ∘ τ)) :
    σ = τ := by
  have sσ : StrictMono (x ∘ σ) := hσ.strictMono_of_injective (hx.comp σ.injective)
  have sτ : StrictMono (x ∘ τ) := hτ.strictMono_of_injective (hx.comp τ.injective)
  have hr : Set.range (x ∘ σ) = Set.range (x ∘ τ) := by
    rw [Set.range_comp, Set.range_comp, σ.range_eq_univ, τ.range_eq_univ]
  have heq : x ∘ σ = x ∘ τ := (sσ.range_inj sτ).1 hr
  ext k
  have := congrFun heq k
  exact congrArg Fin.val (hx this)

theorem solution_main : type_of% @OMA.S_arxiv_2011_14851.main := by
  intro n a x₀ t
  apply ae_restrict_of_ae
  filter_upwards [ae_injective (n + 1)] with x hx
  apply sq_sum_of_unique
  intro σ τ hσ hτ
  unfold orderedTerm at hσ hτ
  by_cases h1 : Monotone (x ∘ σ) ∧ x (σ (Fin.last n)) ≤ t
  · by_cases h2 : Monotone (x ∘ τ) ∧ x (τ (Fin.last n)) ≤ t
    · exact perm_unique x hx σ τ h1.1 h2.1
    · exact absurd (if_neg h2) hτ
  · exact absurd (if_neg h1) hσ

end OMA.P_arxiv_2011_14851

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main :=
  OMA.P_arxiv_2011_14851.solution_main
