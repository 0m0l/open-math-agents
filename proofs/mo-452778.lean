import OMAStatements.S_mo_452778

open OMA.S_mo_452778 Quiver

private theorem pathCombination_apply {K : Type*} [Field K] {V : Type*} [Quiver V]
    {ι : Type*} (M : ι → PathRep K V) (S : Set ι) {x y : V}
    (c : Quiver.Path x y →₀ K) (i : S) :
    Finsupp.linearCombination K (PathColumn M S) c i = BlockAction (M i) c := by
  simp only [Finsupp.linearCombination_apply, BlockAction, PathColumn, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply]

private theorem representationAction_eq_zero {K : Type*} [Field K] {V : Type*}
    [Quiver V] [Fintype V] (M : PathRep K V) (a : PathCoefficients K V) :
    RepresentationAction M a = 0 ↔ ∀ x y, BlockAction M (a x y) = 0 := by
  classical
  constructor
  · intro h x y
    apply LinearMap.ext
    intro z
    let w : ∀ v : V, M.space v := Pi.single x z
    have hz := congrArg (fun f : Module.End K (∀ v : V, M.space v) => f w y) h
    have hsum : (∑ v : V, BlockAction M (a v y) (w v)) = 0 := by
      simpa [RepresentationAction, LinearMap.sum_apply] using hz
    rw [Finset.sum_eq_single x] at hsum
    · simpa [w] using hsum
    · intro v _ hv
      simp [w, Pi.single_eq_of_ne hv]
    · simp
  · intro h
    apply LinearMap.ext
    intro z
    funext y
    simp [RepresentationAction, h]

private theorem faithful_iff_blocks {K : Type*} [Field K] {V : Type*}
    [Quiver V] [Fintype V] {ι : Type*} (M : ι → PathRep K V) (S : Set ι) :
    Faithful M S ↔ ∀ x y : V, LinearIndependent K (PathColumn M S (x := x) (y := y)) := by
  classical
  have actionZero (a : PathCoefficients K V) :
      (LinearMap.pi fun i : S => RepresentationAction (M i)) a = 0 ↔
        ∀ (i : S) x y, BlockAction (M i) (a x y) = 0 := by
    constructor
    · intro h i
      exact (representationAction_eq_zero (M i) a).mp (congrFun h i)
    · intro h
      funext i
      exact (representationAction_eq_zero (M i) a).mpr (h i)
  unfold Faithful
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h x y
    rw [linearIndependent_iff]
    intro c hc
    let a : PathCoefficients K V := Pi.single x (Pi.single y c)
    have ha : (LinearMap.pi fun i : S => RepresentationAction (M i)) a = 0 := by
      apply (actionZero a).mpr
      intro i x' y'
      by_cases hx : x' = x
      · subst x'
        by_cases hy : y' = y
        · subst y'
          simpa [a, pathCombination_apply] using congrFun hc i
        · simp [a, Pi.single_eq_of_ne hy]
      · simp [a, Pi.single_eq_of_ne hx]
    simpa [a] using congrArg (fun b : PathCoefficients K V => b x y) (h a ha)
  · intro h a ha
    funext x y
    apply (linearIndependent_iff.mp (h x y)) (a x y)
    funext i
    rw [pathCombination_apply, Pi.zero_apply]
    exact (actionZero a).mp ha i x y

private theorem sourcePath {V : Type*} [Quiver V] {N : ℕ}
    (height : V → Fin (N + 1)) (increases : ∀ {x y}, (x ⟶ y) → height x < height y)
    (x : V) : ∃ s, IsSource s ∧ Nonempty (Quiver.Path s x) := by
  classical
  refine (measure (fun z : V => (height z).val)).wf.induction
    (C := fun z => ∃ s, IsSource s ∧ Nonempty (Quiver.Path s z)) x ?_
  intro x ih
  by_cases hx : IsSource x
  · exact ⟨x, hx, ⟨Quiver.Path.nil⟩⟩
  · unfold IsSource at hx
    push Not at hx
    obtain ⟨y, ⟨e⟩⟩ := hx
    obtain ⟨s, hs, ⟨p⟩⟩ := ih y (increases e)
    exact ⟨s, hs, ⟨p.cons e⟩⟩

private theorem sinkPath {V : Type*} [Quiver V] {N : ℕ}
    (height : V → Fin (N + 1)) (increases : ∀ {x y}, (x ⟶ y) → height x < height y)
    (x : V) : ∃ t, IsSink t ∧ Nonempty (Quiver.Path x t) := by
  classical
  refine (measure (fun z : V => N - (height z).val)).wf.induction
    (C := fun z => ∃ t, IsSink t ∧ Nonempty (Quiver.Path z t)) x ?_
  intro x ih
  by_cases hx : IsSink x
  · exact ⟨x, hx, ⟨Quiver.Path.nil⟩⟩
  · unfold IsSink at hx
    push Not at hx
    obtain ⟨y, ⟨e⟩⟩ := hx
    have hstep : N - (height y).val < N - (height x).val := by
      have hxy : (height x).val < (height y).val := increases e
      have hyN := (height y).isLt
      omega
    obtain ⟨t, ht, ⟨p⟩⟩ := ih y hstep
    exact ⟨t, ht, ⟨e.toPath.comp p⟩⟩

private theorem rankCriterion {K : Type*} [Field K] {V : Type*} [Quiver V] [Fintype V]
    {ι : Type*} {N : ℕ} (height : V → Fin (N + 1))
    (increases : ∀ {x y}, (x ⟶ y) → height x < height y)
    (M : ι → PathRep K V) (S : Set ι) :
    Faithful M S ↔ FullSourceSinkRank M S := by
  rw [faithful_iff_blocks]
  constructor
  · exact fun h x y _ _ => h x y
  · intro full x y
    obtain ⟨s, hs, ⟨before⟩⟩ := sourcePath height increases x
    obtain ⟨t, ht, ⟨suffix⟩⟩ := sinkPath height increases y
    let pad : Quiver.Path x y → Quiver.Path s t := fun p => (before.comp p).comp suffix
    have hpad : Function.Injective pad :=
      suffix.comp_injective_left.comp before.comp_injective_right
    let extend :
        (∀ i : S, (M i).space x →ₗ[K] (M i).space y) →ₗ[K]
          (∀ i : S, (M i).space s →ₗ[K] (M i).space t) :=
      { toFun := fun D i =>
          ((M i).action suffix).comp ((D i).comp ((M i).action before))
        map_add' := by
          intro D E
          funext i
          ext m
          simp
        map_smul' := by
          intro c D
          funext i
          ext m
          simp }
    apply LinearIndependent.of_comp extend
    have heq : extend ∘ PathColumn M S = PathColumn M S ∘ pad := by
      funext p i
      change _ = (M i).action ((before.comp p).comp suffix)
      rw [(M i).compose, (M i).compose]
      rfl
    rw [heq]
    exact (full s t hs ht).comp pad hpad

private theorem privateWitness_iff {K : Type*} [Field K] {V : Type*} [Quiver V]
    {ι : Type*} (M : ι → PathRep K V) (S : Set ι) (i : ι)
    (hfull : FullSourceSinkRank M S) :
    (¬ FullSourceSinkRank M (S \ {i})) ↔ PrivateWitness M S i := by
  classical
  constructor
  · intro h
    unfold FullSourceSinkRank at h
    push Not at h
    obtain ⟨x, y, hx, hy, hn⟩ := h
    obtain ⟨c, hc, hne⟩ := not_linearIndependent_iff_linearCombination.mp hn
    have hother (j : ι) (hj : j ∈ S) (hji : j ≠ i) : BlockAction (M j) c = 0 := by
      let k : ↥(S \ {i}) := ⟨j, hj, by simpa using hji⟩
      simpa [pathCombination_apply, k] using congrFun hc k
    refine ⟨x, y, hx, hy, c, ?_, hother⟩
    intro hi
    apply hne
    apply (linearIndependent_iff.mp (hfull x y hx hy)) c
    funext j
    rw [pathCombination_apply, Pi.zero_apply]
    by_cases hj : (j : ι) = i
    · exact (congrArg (fun k : ι => BlockAction (M k) c = 0) hj).mpr hi
    · exact hother j j.property hj
  · rintro ⟨x, y, hx, hy, c, hne, hother⟩ h
    apply hne
    suffices c = 0 by simp [this]
    apply (linearIndependent_iff.mp (h x y hx hy)) c
    funext ⟨j, hj⟩
    rw [pathCombination_apply, Pi.zero_apply]
    exact hother j hj.1 (by simpa using hj.2)

theorem OMA.solution : type_of% @OMA.S_mo_452778.main := by
  intro K _ V _ _ ι N height increases M S
  simp only [rankCriterion height increases M]
  constructor
  · rintro ⟨hfull, hminimal⟩
    exact ⟨hfull, fun i hi => (privateWitness_iff M S i hfull).mp (hminimal i hi)⟩
  · rintro ⟨hfull, hprivate⟩
    exact ⟨hfull, fun i hi => (privateWitness_iff M S i hfull).mpr (hprivate i hi)⟩
