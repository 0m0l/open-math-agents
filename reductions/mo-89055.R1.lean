import OMAStatements.S_mo_89055

-- Credit: @bigdegenenergy

namespace OMA.R_mo_89055_R1

open OMA.S_mo_89055
open scoped BigOperators

/-- Exact enumeration for finite point manifolds, including the empty one. -/
def H1 : Prop :=
  ∀ (v₀ : ℕ) (K₀ : Faces v₀), IsSimplicialComplex K₀ →
    IsLocallyEuclidean 0 (Realization K₀) →
      ∀ N : ℕ, count K₀ 0 N = if N = v₀ then 1 else 0

/-- The remaining growth bound for closed manifolds of positive dimension. -/
def H2 : Prop :=
  ∀ (d v₀ : ℕ) (K₀ : Faces v₀), 0 < d → IsSimplicialComplex K₀ →
    IsLocallyEuclidean d (Realization K₀) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (count K₀ d N : ℝ) ≤ C ^ N

section

private theorem discrete_of_zero_charts {X : Type} [TopologicalSpace X]
    (h : IsLocallyEuclidean 0 X) : DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨U, hU, hx, ⟨e⟩⟩ := h x
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
    constructor
    intro a b
    ext i
    exact Fin.elim0 i
  have he : Subsingleton U := ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
  have hopen : IsOpen ({⟨x, hx⟩} : Set U) := isOpen_discrete _
  simpa using hU.isOpenMap_subtype_val _ hopen

/-- Distinct vertices in one face give a nonconstant segment in the realization. -/
private theorem faces_of_discrete {v : ℕ} {K : Faces v}
    (hK : IsSimplicialComplex K) [DiscreteTopology (Realization K)] (s : Finset (Fin v)) :
    s ∈ K ↔ s = ∅ ∨ ∃ i, s = {i} := by
  constructor
  · intro hs
    by_cases hse : s = ∅
    · exact Or.inl hse
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hse
      right
      refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, ?_⟩⟩
      intro j hj
      by_contra hji
      let f : unitInterval → Realization K := fun t =>
        ⟨fun k => Pi.single (M := fun _ : Fin v => ℝ) i (1 - (t : ℝ)) k +
          Pi.single (M := fun _ : Fin v => ℝ) j (t : ℝ) k, by
          refine ⟨?_, ?_, s, hs, ?_⟩
          · intro k
            apply add_nonneg
            · by_cases hki : k = i
              · subst k
                simpa only [Pi.single_eq_same] using sub_nonneg.mpr t.property.2
              · rw [Pi.single_eq_of_ne hki]
            · by_cases hkj : k = j
              · subst k
                simpa only [Pi.single_eq_same] using t.property.1
              · rw [Pi.single_eq_of_ne hkj]
          · rw [Finset.sum_add_distrib, Fintype.sum_pi_single', Fintype.sum_pi_single',
              sub_add_cancel]
          · intro k hk
            have hki : k ≠ i := fun e => hk (e.symm ▸ hi)
            have hkj : k ≠ j := fun e => hk (e.symm ▸ hj)
            simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]⟩
      have hf : Continuous f := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro k
        change Continuous (fun t : unitInterval =>
          Pi.single (M := fun _ : Fin v => ℝ) i (1 - (t : ℝ)) k +
            Pi.single (M := fun _ : Fin v => ℝ) j (t : ℝ) k)
        apply Continuous.add
        · by_cases hki : k = i
          · subst k
            simp only [Pi.single_eq_same]
            fun_prop
          · simp only [Pi.single_eq_of_ne hki]
            exact continuous_const
        · by_cases hkj : k = j
          · subst k
            simpa only [Pi.single_eq_same] using
              (continuous_subtype_val : Continuous (fun t : unitInterval => (t : ℝ)))
          · simp only [Pi.single_eq_of_ne hkj]
            exact continuous_const
      have he : f 0 = f 1 := (isPreconnected_range hf).subsingleton
        (Set.mem_range_self 0) (Set.mem_range_self 1)
      have he' := congrArg (fun x : Realization K => x.val i) he
      change Pi.single (M := fun _ : Fin v => ℝ) i (1 - ((0 : unitInterval) : ℝ)) i +
          Pi.single (M := fun _ : Fin v => ℝ) j ((0 : unitInterval) : ℝ) i =
        Pi.single (M := fun _ : Fin v => ℝ) i (1 - ((1 : unitInterval) : ℝ)) i +
          Pi.single (M := fun _ : Fin v => ℝ) j ((1 : unitInterval) : ℝ) i at he'
      norm_num [Pi.single_eq_of_ne (Ne.symm hji)] at he'
  · rintro (rfl | ⟨i, rfl⟩)
    · exact hK.1
    · exact hK.2.2 i

private theorem card_zero_faces {v : ℕ} {K : Faces v} (hK : IsSimplicialComplex K) :
    topSimplexCount K 0 = v := by
  let f : Fin v → {s : Finset (Fin v) // s ∈ K ∧ s.card = 0 + 1} :=
    fun i => ⟨{i}, hK.2.2 i, Finset.card_singleton i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have h' := congrArg Subtype.val h
      change ({i} : Finset (Fin v)) = {j} at h'
      simpa using h'
    · intro s
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property.2
      exact ⟨i, Subtype.ext hi.symm⟩
  simpa [topSimplexCount] using (Nat.card_congr (Equiv.ofBijective f hf)).symm

private theorem card_discrete_realization {v : ℕ} {K : Faces v}
    (hK : IsSimplicialComplex K) [DiscreteTopology (Realization K)] :
    Nat.card (Realization K) = v := by
  let f : Fin v → Realization K := fun i =>
    ⟨Pi.single i (1 : ℝ), by
      refine ⟨?_, Fintype.sum_pi_single' i 1, {i}, hK.2.2 i, ?_⟩
      · intro j
        by_cases hji : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne hji]
      · intro j hj
        exact Pi.single_eq_of_ne (by simpa using hj) _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      by_contra hij
      have h' := congrArg (fun x : Realization K => x.val i) h
      change Pi.single (M := fun _ : Fin v => ℝ) i 1 i =
        Pi.single (M := fun _ : Fin v => ℝ) j 1 i at h'
      simp [Pi.single_eq_of_ne hij] at h'
    · intro x
      obtain ⟨s, hs, hxs⟩ := x.property.2.2
      rcases (faces_of_discrete hK s).mp hs with rfl | ⟨i, rfl⟩
      · have hz : ∑ j, x.val j = 0 := by simp [hxs]
        rw [x.property.2.1] at hz
        exact (one_ne_zero hz).elim
      · have hxi : x.val i = 1 := by
          calc
            x.val i = ∑ j, x.val j := (Finset.sum_eq_single i
              (fun j _ hji => hxs j (by simpa using hji)) (by simp)).symm
            _ = 1 := x.property.2.1
        refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
        change Pi.single (M := fun _ : Fin v => ℝ) i 1 j = x.val j
        by_cases hji : j = i
        · subst j
          simpa only [Pi.single_eq_same] using hxi.symm
        · rw [Pi.single_eq_of_ne hji, hxs j (by simpa using hji)]
  simpa using (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- There is one isomorphism class precisely at the number of points. -/
theorem prove_H1 : H1 := by
  classical
  intro v₀ K₀ hK₀ hloc N
  have : DiscreteTopology (Realization K₀) := discrete_of_zero_charts hloc
  have hcard₀ := card_discrete_realization hK₀
  have hv (v : ℕ) (K : Triangulations K₀ 0 N v) : v = N ∧ v = v₀ := by
    obtain ⟨e⟩ := K.property.2.2
    have : DiscreteTopology (Realization K.val) := e.discreteTopology_iff.mpr inferInstance
    exact ⟨(card_zero_faces K.property.1).symm.trans K.property.2.1,
      (card_discrete_realization K.property.1).symm.trans
        ((Nat.card_congr e.toEquiv).trans hcard₀)⟩
  have hzero (v : ℕ) (hne : ¬ (v = N ∧ v = v₀)) :
      Nat.card (Quot (fun K L : Triangulations K₀ 0 N v =>
        IsCombinatoriallyIsomorphic K.val L.val)) = 0 := by
    rw [Nat.card_eq_zero]
    left
    constructor
    intro q
    induction q using Quot.ind with
    | mk K => exact hne (hv v K)
  have hone :
      Nat.card (Quot (fun K L : Triangulations K₀ 0 v₀ v₀ =>
        IsCombinatoriallyIsomorphic K.val L.val)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    constructor
    · refine ⟨?_⟩
      intro q r
      induction q using Quot.ind with
      | mk K =>
        induction r using Quot.ind with
        | mk L =>
          obtain ⟨eK⟩ := K.property.2.2
          obtain ⟨eL⟩ := L.property.2.2
          have : DiscreteTopology (Realization K.val) :=
            eK.discreteTopology_iff.mpr inferInstance
          have : DiscreteTopology (Realization L.val) :=
            eL.discreteTopology_iff.mpr inferInstance
          apply Quot.sound
          refine ⟨Equiv.refl _, fun s => ?_⟩
          simpa using (faces_of_discrete K.property.1 s).trans
            (faces_of_discrete L.property.1 s).symm
    · exact ⟨Quot.mk _ ⟨K₀, hK₀, card_zero_faces hK₀, ⟨Homeomorph.refl _⟩⟩⟩
  by_cases hN : N = v₀
  · subst N
    rw [if_pos rfl]
    unfold count
    rw [Finset.sum_eq_single v₀]
    · exact hone
    · intro v _ hne
      exact hzero v (fun h => hne h.2)
    · simp
  · rw [if_neg hN]
    unfold count
    apply Finset.sum_eq_zero
    intro v _
    exact hzero v (fun h => hN (h.1.symm.trans h.2))

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_89055.main := by
  intro h₁ h₂ d v₀ K₀ hK₀ hloc
  cases d with
  | zero =>
    refine ⟨1, zero_lt_one, fun N => ?_⟩
    rw [h₁ v₀ K₀ hK₀ hloc N, one_pow]
    split <;> norm_num
  | succ d => exact h₂ (d + 1) v₀ K₀ (Nat.succ_pos d) hK₀ hloc

end OMA.R_mo_89055_R1
