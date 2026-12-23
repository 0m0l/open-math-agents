import OMAStatements.S_arxiv_2609_00777
import Mathlib

namespace OMA.P_arxiv_2609_00777

open OMA.S_arxiv_2609_00777

theorem one_mem_aff {Ω : Type*} (A : Set (Ω → ℝ)) : (1 : Ω → ℝ) ∈ affineSpan A :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem mem_aff {Ω : Type*} (A : Set (Ω → ℝ)) (a : Ω → ℝ) (h : a ∈ A) : a ∈ affineSpan A :=
  Submodule.subset_span (Set.mem_insert_of_mem _ h)

theorem aff_eq {Ω : Type*} (A B : Set (Ω → ℝ)) (hA : ∀ a ∈ A, a ∈ affineSpan B)
    (hB : ∀ b ∈ B, b ∈ affineSpan A) : affineSpan A = affineSpan B := by
  apply le_antisymm
  · exact Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨one_mem_aff B, hA⟩)
  · exact Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨one_mem_aff A, hB⟩)

theorem observed_map {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) :
    observed T (fun ω => numericMap f (c ω)) = observed T c := by
  unfold observed
  apply Finset.filter_congr
  intro ω _
  dsimp only
  cases c ω <;> rfl

theorem impute_lin {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f g : ℝ → ℝ) (a d : ℝ)
    (hfg : ∀ x, f x = g x + a * x + d) (hne : (observed T c).Nonempty) :
    impute T (fun ω => numericMap f (c ω)) =
      impute T (fun ω => numericMap g (c ω)) + a • impute T c + d • (1 : Ω → ℝ) := by
  have hcard : ((observed T c).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 hne).ne'
  have hsum : (∑ s ∈ observed T c, (numericMap f (c s)).elim id (fun _ => (0:ℝ))) =
      (∑ s ∈ observed T c, (numericMap g (c s)).elim id (fun _ => (0:ℝ)))
        + a * (∑ s ∈ observed T c, (c s).elim id (fun _ => (0:ℝ)))
        + (observed T c).card * d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [show ((observed T c).card : ℝ) * d = ∑ s ∈ observed T c, d by simp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    unfold observed at hs
    rw [Finset.mem_filter] at hs
    rcases h : c s with x | u
    · simp [numericMap, hfg]
    · rw [h] at hs
      simp at hs
  funext ω
  have ef : impute T (fun ω => numericMap f (c ω)) ω = (numericMap f (c ω)).elim id (fun _ =>
      (∑ s ∈ observed T c, (numericMap f (c s)).elim id (fun _ => (0:ℝ)))
        / (observed T c).card) := by
    unfold impute; rw [observed_map]
  have eg : impute T (fun ω => numericMap g (c ω)) ω = (numericMap g (c ω)).elim id (fun _ =>
      (∑ s ∈ observed T c, (numericMap g (c s)).elim id (fun _ => (0:ℝ)))
        / (observed T c).card) := by
    unfold impute; rw [observed_map]
  have ec : impute T c ω = (c ω).elim id (fun _ =>
      (∑ s ∈ observed T c, (c s).elim id (fun _ => (0:ℝ)))
        / (observed T c).card) := rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  rw [ef, eg, ec, hsum]
  generalize (∑ s ∈ observed T c, (numericMap g (c s)).elim id (fun _ => (0:ℝ))) = A
  generalize (∑ s ∈ observed T c, (c s).elim id (fun _ => (0:ℝ))) = B
  generalize c ω = z
  cases z with
  | inl x => simp [numericMap, hfg]
  | inr u =>
    simp only [numericMap, Sum.elim_inr]
    field_simp

theorem measurable_numericMap (f : ℝ → ℝ) (hf : Measurable f) : Measurable (numericMap f) := by
  unfold numericMap
  exact Measurable.sumElim (measurable_inl.comp hf) measurable_inr

theorem solution_main : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hobs Z₂ Z₃ base h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · have hg : Measurable (fun x : ι → Cell =>
          (x, fun j => numericMap H₂ (x (p₂ j)), fun j => numericMap H₃ (x (p₃ j)))) := by
        have m2 : Measurable H₂ := by unfold H₂; fun_prop
        have m3 : Measurable H₃ := by unfold H₃; fun_prop
        refine Measurable.prodMk measurable_id (Measurable.prodMk ?_ ?_)
        · exact measurable_pi_lambda _ fun j =>
            (measurable_numericMap _ m2).comp (measurable_pi_apply _)
        · exact measurable_pi_lambda _ fun j =>
            (measurable_numericMap _ m3).comp (measurable_pi_apply _)
      have hcomp : (fun ω => (X ω, Z₂ ω, Z₃ ω)) = (fun x : ι → Cell =>
          (x, fun j => numericMap H₂ (x (p₂ j)), fun j => numericMap H₃ (x (p₃ j)))) ∘ X := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hg.comap_le
    · have hcomp : X = Prod.fst ∘ (fun ω => (X ω, Z₂ ω, Z₃ ω)) := rfl
      conv_lhs => rw [hcomp]
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  · have key : ∀ j, h₂ j = impute T (fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j)))
        + (0:ℝ) • base (p₂ j) + (-1:ℝ) • (1 : Ω → ℝ) := by
      intro j
      exact impute_lin T (fun ω => X ω (p₂ j)) H₂ (fun x => x ^ 2) 0 (-1)
        (fun x => by unfold H₂; ring) (hobs _)
    apply aff_eq
    · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact mem_aff _ _ (Or.inl ⟨i, rfl⟩)
      · rw [key j]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mem_aff _ _ (Or.inr ⟨j, rfl⟩)
        · exact Submodule.smul_mem _ _ (mem_aff _ _ (Or.inl ⟨p₂ j, rfl⟩))
        · exact Submodule.smul_mem _ _ (one_mem_aff _)
    · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact mem_aff _ _ (Or.inl ⟨i, rfl⟩)
      · have e : impute T (fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) =
            h₂ j - (0:ℝ) • base (p₂ j) - (-1:ℝ) • (1 : Ω → ℝ) := by
          rw [key j]; abel
        beta_reduce
        rw [e]
        refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
        · exact mem_aff _ _ (Or.inr ⟨j, rfl⟩)
        · exact Submodule.smul_mem _ _ (mem_aff _ _ (Or.inl ⟨p₂ j, rfl⟩))
        · exact Submodule.smul_mem _ _ (one_mem_aff _)
  · have key : ∀ j, h₃ j = impute T (fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j)))
        + (-2:ℝ) • base (p₃ j) + (0:ℝ) • (1 : Ω → ℝ) := by
      intro j
      exact impute_lin T (fun ω => X ω (p₃ j)) H₃ (fun x => x ^ 3) (-2) 0
        (fun x => by unfold H₃; ring) (hobs _)
    apply aff_eq
    · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact mem_aff _ _ (Or.inl ⟨i, rfl⟩)
      · rw [key j]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mem_aff _ _ (Or.inr ⟨j, rfl⟩)
        · exact Submodule.smul_mem _ _ (mem_aff _ _ (Or.inl ⟨p₃ j, rfl⟩))
        · exact Submodule.smul_mem _ _ (one_mem_aff _)
    · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact mem_aff _ _ (Or.inl ⟨i, rfl⟩)
      · have e : impute T (fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) =
            h₃ j - (-2:ℝ) • base (p₃ j) - (0:ℝ) • (1 : Ω → ℝ) := by
          rw [key j]; abel
        beta_reduce
        rw [e]
        refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
        · exact mem_aff _ _ (Or.inr ⟨j, rfl⟩)
        · exact Submodule.smul_mem _ _ (mem_aff _ _ (Or.inl ⟨p₃ j, rfl⟩))
        · exact Submodule.smul_mem _ _ (one_mem_aff _)
  · intro C m s hs
    apply aff_eq
    · rintro a ⟨j, rfl⟩
      have e : (fun ω => (C j ω - m j) / s j) =
          (1 / s j) • C j + (-(m j) / s j) • (1 : Ω → ℝ) := by
        funext ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        field_simp
        ring
      beta_reduce
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_aff _ _ ⟨j, rfl⟩))
        (Submodule.smul_mem _ _ (one_mem_aff _))
    · rintro a ⟨j, rfl⟩
      have e : C j = s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) := by
        funext ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        field_simp [hs j]
        ring
      rw [e]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (mem_aff _ _ ⟨j, rfl⟩))
        (Submodule.smul_mem _ _ (one_mem_aff _))

end OMA.P_arxiv_2609_00777

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main :=
  OMA.P_arxiv_2609_00777.solution_main
