import OMAStatements.S_mo_436010
import Mathlib

lemma OMA.P436010.part1 (E : Type) [MetricSpace E] [CompleteSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (b : ℕ → E)
    (hb : Submodule.span ℝ (Set.range b) = ⊤) : FiniteDimensional ℝ E := by
  let V : ℕ → Submodule ℝ E := fun n => Submodule.span ℝ (b '' Set.Iio n)
  have hfin : ∀ n, FiniteDimensional ℝ (V n) := fun n =>
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image b)
  have hclosed : ∀ n, IsClosed ((V n : Set E)) := fun n => (V n).closed_of_finiteDimensional
  have hmono : Monotone V := by
    intro m n hmn
    exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))
  have hunion : ⋃ n, (V n : Set E) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ Submodule.span ℝ (Set.range b) := by rw [hb]; trivial
    have hr : Set.range b = ⋃ n, b '' Set.Iio n := by
      ext y; simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i + 1, i, Nat.lt_succ_self i, rfl⟩
      · rintro ⟨_, i, _, rfl⟩; exact ⟨i, rfl⟩
    rw [hr, Submodule.span_iUnion] at hx
    rw [Submodule.mem_iSup_of_directed _ hmono.directed_le] at hx
    obtain ⟨n, hn⟩ := hx
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hclosed hunion
  have htop : V n = ⊤ := (V n).eq_top_of_nonempty_interior' hn
  have := hfin n
  rw [htop] at this
  exact LinearEquiv.finiteDimensional Submodule.topEquiv

theorem OMA.solution : type_of% @OMA.S_mo_436010.main := by
  refine ⟨OMA.P436010.part1, ?_⟩
  intro E _ _ _ _ _ _
  refine ⟨fun e => ?_⟩
  have hspan : Submodule.span ℝ (Set.range fun n : ℕ => e (Finsupp.single n 1)) = ⊤ := by
    have h1 : Set.range (fun n : ℕ => e (Finsupp.single n 1)) =
        e '' Set.range (fun n : ℕ => Finsupp.single n (1 : ℝ)) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    erw [Submodule.span_image (e : (ℕ →₀ ℝ) →ₗ[ℝ] E)]
    have h2 : Submodule.span ℝ (Set.range fun n : ℕ => Finsupp.single n (1 : ℝ)) = ⊤ :=
      (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)).span_eq
    rw [h2, Submodule.map_top]
    exact LinearEquiv.range e
  have hE := OMA.P436010.part1 E _ hspan
  have : FiniteDimensional ℝ (ℕ →₀ ℝ) := LinearEquiv.finiteDimensional e.symm
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ))
  exact not_finite ℕ
