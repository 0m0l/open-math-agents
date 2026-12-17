import OMAStatements.S_mo_416857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416857.main := by
  intro ι _ _ H hH
  classical
  let Z : (Finset ι → ℝ) →ₗ[ℝ] (Finset ι → ℝ) :=
    { toFun := fun f T => ∑ y ∈ Finset.Iic T, f y
      map_add' := fun f g => by funext T; simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by funext T; simp [Finset.mul_sum] }
  have hZ : ∀ f T, Z f T = ∑ y ∈ Finset.Iic T, f y := fun f T => rfl
  have hZinj : Function.Injective Z := by
    intro f f' h
    funext x
    rw [IncidenceAlgebra.moebius_inversion_bot (𝕜 := ℝ) f (Z f) (fun x => rfl) x,
      IncidenceAlgebra.moebius_inversion_bot (𝕜 := ℝ) f' (Z f') (fun x => rfl) x, h]
  have hZsurj : Function.Surjective Z := LinearMap.injective_iff_surjective.mp hZinj
  have hkey : ∀ (f : Finset ι → ℝ) (S : Finset ι),
      (∑ y, if ¬Disjoint y S then f y else 0) = Z f Finset.univ - Z f Sᶜ := by
    intro f S
    rw [hZ, hZ]
    have h1 : ∑ y ∈ Finset.Iic Sᶜ, f y = ∑ y, if Disjoint y S then f y else 0 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y
      simp [Finset.subset_compl_iff_disjoint_right]
    have h2 : Finset.Iic (Finset.univ : Finset ι) = Finset.univ := by
      ext y; simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp_all
  have hsub : ∀ (w : {a : Finset ι // a.Nonempty} → ℝ) (S : Finset ι),
      (∑ a with ¬Disjoint a.val S, w a) =
        ∑ y, if ¬Disjoint y S then (if h : y.Nonempty then w ⟨y, h⟩ else 0) else 0 := by
    intro w S
    rw [Finset.sum_filter]
    rw [← Finset.sum_filter_of_ne (p := fun y : Finset ι => y.Nonempty)]
    · rw [Finset.sum_subtype (Finset.univ.filter (fun y : Finset ι => y.Nonempty))
        (p := fun y : Finset ι => y.Nonempty) (by simp)]
      apply Finset.sum_congr rfl
      intro a _
      rw [dif_pos a.2]
    · intro y _ hy
      by_contra hne
      apply hy
      simp [hne]
  have hext : ∀ (f : Finset ι → ℝ), f ∅ = 0 → ∀ S : Finset ι,
      (∑ y, if ¬Disjoint y S then (if h : y.Nonempty then f y else 0) else 0) =
        ∑ y, if ¬Disjoint y S then f y else 0 := by
    intro f hf0 S
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y.Nonempty
    · rw [dif_pos hy]
    · rw [Finset.not_nonempty_iff_eq_empty] at hy
      subst hy
      simp
  let G : Finset ι → ℝ := fun T => H Finset.univ - H Tᶜ
  obtain ⟨f, hf⟩ := hZsurj G
  have hI0 : Finset.Iic (∅ : Finset ι) = {∅} := by
    ext y; simp [Finset.subset_empty]
  have hf0 : f ∅ = 0 := by
    have := congrFun hf ∅
    rw [hZ, hI0, Finset.sum_singleton] at this
    simpa [G] using this
  refine ⟨fun a => f a.val, ?_, ?_⟩
  · intro S
    simp only
    rw [hsub (fun a => f a.val) S]
    simp only
    rw [hext f hf0 S, hkey, hf]
    simp [G, hH]
  · intro w hw
    let f' : Finset ι → ℝ := fun y => if h : y.Nonempty then w ⟨y, h⟩ else 0
    have hf'0 : f' ∅ = 0 := by simp [f']
    have hw' : ∀ S, (∑ y, if ¬Disjoint y S then f' y else 0) = H S := by
      intro S
      rw [← hw S, hsub w S, ← hext f' hf'0 S]
    have hZ0 : Z f' ∅ = 0 := by rw [hZ, hI0, Finset.sum_singleton]; exact hf'0
    have hZu : Z f' Finset.univ = H Finset.univ := by
      have := hkey f' Finset.univ
      rw [hw' Finset.univ, Finset.compl_univ, hZ0, sub_zero] at this
      exact this.symm
    have hZZ : Z f' = Z f := by
      rw [hf]
      funext T
      have := hkey f' Tᶜ
      rw [hw' Tᶜ, compl_compl, hZu] at this
      simp only [G]
      linarith
    have := hZinj hZZ
    funext a
    have h2 := congrFun this a.val
    simp only [f', dif_pos a.2] at h2
    exact h2
