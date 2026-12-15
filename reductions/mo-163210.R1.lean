import OMAStatements.S_mo_163210

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_163210_R1

open OMA.S_mo_163210 (ContainsCopy)
open TopologicalSpace

/-- A separable range cannot accommodate the standard unit vectors of an uncountable `lp`. -/
def H1 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (Γ : Type) (Z : Type) [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] [SeparableSpace Z],
    ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) Z → Countable Γ

def H2 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (Γ : Type) [Infinite Γ] [Countable Γ]
    (Y Z : Type) [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z] [CompleteSpace Y] [CompleteSpace Z],
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) Y →
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) Z →
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) (Y × Z)

def H3 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (Γ : Type) [Infinite Γ]
    (Y Z : Type) [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z] [CompleteSpace Y] [CompleteSpace Z],
    ¬ Countable Γ → (¬ SeparableSpace Y ∨ ¬ SeparableSpace Z) →
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) Y →
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) Z →
    ¬ ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) (Y × Z)

theorem separable_case : H1 := by
  classical
  intro 𝕜 _ Γ Z _ _ _ h
  obtain ⟨T, c, hc, hT⟩ := h
  let v : Γ → lp (fun _ : Γ => 𝕜) 2 := fun i => lp.single 2 i 1
  have hsep (i j : Γ) (hij : i ≠ j) : c ≤ dist (T (v i)) (T (v j)) := by
    have hi := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (v i - v j) i
    have hv : (v i - v j) i = (1 : 𝕜) := by
      change v i i - v j i = _
      simp [v, Pi.single_eq_of_ne hij]
    rw [hv, norm_one] at hi
    rw [dist_eq_norm, ← map_sub]
    exact (le_mul_of_one_le_right hc.le hi).trans (hT _)
  obtain ⟨d, hd⟩ := exists_dense_seq (α := Z)
  have hnear (i : Γ) : ∃ n, dist (T (v i)) (d n) < c / 2 :=
    hd.exists_dist_lt _ (by positivity)
  choose f hf using hnear
  refine Function.Injective.countable (f := f) ?_
  intro i j he
  by_contra hij
  have htri := dist_triangle (T (v i)) (d (f i)) (T (v j))
  rw [dist_comm (d (f i)), he] at htri
  have hfi := hf i
  rw [he] at hfi
  linarith [hsep i j hij, hfi, hf j]

private lemma binary_to_finite (𝕜 : Type) [RCLike 𝕜]
    (W : Type) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Nontrivial W]
    (hprod : ∀ (Y Z : Type) [NormedAddCommGroup Y] [NormedAddCommGroup Z]
      [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z] [CompleteSpace Y] [CompleteSpace Z],
      ¬ ContainsCopy 𝕜 W Y → ¬ ContainsCopy 𝕜 W Z → ¬ ContainsCopy 𝕜 W (Y × Z))
    (ι : Type) [Fintype ι] (X : ι → Type) [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace 𝕜 (X i)] [∀ i, CompleteSpace (X i)]
    (hX : ∀ i, ¬ ContainsCopy 𝕜 W (X i)) : ¬ ContainsCopy 𝕜 W ((i : ι) → X i) := by
  classical
  have hsub : ∀ s : Finset ι, ¬ ContainsCopy 𝕜 W ((i : s) → X i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rintro ⟨T, c, hc, hT⟩
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      have hz : ‖T w‖ ≤ 0 := (pi_norm_le_iff_of_nonneg le_rfl).2 (by simp)
      exact (not_lt_of_ge ((hT w).trans hz)) (mul_pos hc (norm_pos_iff.mpr hw))
    | @insert a s ha ih =>
      rintro ⟨T, c, hc, hT⟩
      let a' : (insert a s : Finset ι) := ⟨a, Finset.mem_insert_self a s⟩
      let inc (i : s) : (insert a s : Finset ι) := ⟨i, Finset.mem_insert_of_mem i.2⟩
      let P := (ContinuousLinearMap.proj a').comp T
      let Q := ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj (inc i)).comp T)
      refine hprod (X a) ((i : s) → X i) (hX a) ih ⟨P.prod Q, c, hc, fun w => ?_⟩
      refine (hT w).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_)
      intro i
      rcases Finset.mem_insert.mp i.2 with hi | hi
      · have he : i = a' := Subtype.ext hi
        subst i
        exact le_max_left _ _
      · let j : s := ⟨i, hi⟩
        exact (norm_le_pi_norm (Q w) j).trans (le_max_right _ _)
  rintro ⟨T, c, hc, hT⟩
  let U := ContinuousLinearMap.pi (fun i : (Finset.univ : Finset ι) =>
    (ContinuousLinearMap.proj i.1).comp T)
  refine hsub Finset.univ ⟨U, c, hc, fun w => (hT w).trans ?_⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    (fun i => norm_le_pi_norm (U w) ⟨i, Finset.mem_univ i⟩)

/-- Reduce the finite family to a pair, then distinguish the index cardinality and separability. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_163210.main := by
  classical
  intro h1 h2 h3 𝕜 _ Γ _ ι _ X _ _ _ hX
  let W := lp (fun _ : Γ => 𝕜) 2
  have : Nontrivial W := by
    obtain ⟨i⟩ := (inferInstance : Nonempty Γ)
    refine ⟨⟨lp.single 2 i 1, 0, fun he => ?_⟩⟩
    have hv := congrArg (fun w : W => w i) he
    simpa using hv
  refine binary_to_finite 𝕜 W ?_ ι X hX
  intro Y Z _ _ _ _ _ _ hY hZ
  by_cases hΓ : Countable Γ
  · letI := hΓ
    exact h2 𝕜 Γ Y Z hY hZ
  by_cases hy : SeparableSpace Y
  · by_cases hz : SeparableSpace Z
    · letI := hy
      letI := hz
      exact fun h => hΓ (h1 𝕜 Γ (Y × Z) h)
    · exact h3 𝕜 Γ Y Z hΓ (Or.inr hz) hY hZ
  · exact h3 𝕜 Γ Y Z hΓ (Or.inl hy) hY hZ

end OMA.R_mo_163210_R1
