import OMAStatements.S_mo_223869
import Mathlib

namespace OMA.P255

open OMA.S_mo_223869 Set

theorem signLP_iff {m : ℕ} {I : Type} (A : I → Fin m → ℝ) (t : ℝ) :
    signLP A t ↔ ∃ c : Weights m, ∀ i, t ≤ |mix c (A i)| := by
  constructor
  · rintro ⟨s, c, h⟩
    refine ⟨c, fun i => ?_⟩
    have := h i
    split_ifs at this
    · exact this.trans (le_abs_self _)
    · exact this.trans (neg_le_abs _)
  · rintro ⟨c, h⟩
    refine ⟨fun i => decide (0 ≤ mix c (A i)), c, fun i => ?_⟩
    have := h i
    by_cases h0 : 0 ≤ mix c (A i)
    · simp only [h0, decide_true, if_true]
      rwa [abs_of_nonneg h0] at this
    · simp only [h0, decide_false]
      rwa [abs_of_neg (not_le.mp h0)] at this

theorem key {m : ℕ} [NeZero m] {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (g : X → Fin m → ℝ) (hg : Continuous g) :
    ∃ (c : Weights m) (x₀ : X), ∀ t : ℝ,
      (t ≤ |mix c (g x₀)| ↔ ∀ F : Finset X, ∃ c' : Weights m, ∀ k ∈ F, t ≤ |mix c' (g k)|) ∧
      (t ≤ |mix c (g x₀)| ↔ ∀ x, t ≤ |mix c (g x)|) := by
  haveI : Nonempty (Weights m) := ⟨⟨_, single_mem_stdSimplex ℝ (0 : Fin m)⟩⟩
  let φ : Weights m → X → ℝ := fun c x => |mix c (g x)|
  have hφ : Continuous ↿φ := by
    have : ↿φ = fun p : Weights m × X => |∑ j, (p.1 : Fin m → ℝ) j * g p.2 j| := rfl
    rw [this]
    apply Continuous.abs
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply j).comp (hg.comp continuous_snd))
  have hφc : ∀ c, Continuous (φ c) := fun c => hφ.comp (Continuous.prodMk_right c)
  let V : Weights m → ℝ := fun c => sInf (φ c '' univ)
  have hV : Continuous V := isCompact_univ.continuous_sInf hφ
  obtain ⟨c, -, hc⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hV.continuousOn
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hφc c).continuousOn
  have hVmem : ∀ c', V c' ∈ φ c' '' univ := fun c' =>
    (isCompact_univ.image (hφc c')).sInf_mem (univ_nonempty.image _)
  have hVle : ∀ c' x, V c' ≤ φ c' x := fun c' x =>
    csInf_le (isCompact_univ.image (hφc c')).bddBelow ⟨x, trivial, rfl⟩
  have hVc : V c = φ c x₀ := by
    obtain ⟨x, -, hx⟩ := hVmem c
    apply le_antisymm (hVle c x₀)
    rw [← hx]
    exact hx₀ (mem_univ x)
  refine ⟨c, x₀, fun t => ⟨⟨fun ht F => ⟨c, fun k _ => ht.trans (hx₀ (mem_univ k))⟩, ?_⟩,
    ⟨fun ht x => ht.trans (hx₀ (mem_univ x)), fun h => h x₀⟩⟩⟩
  intro hF
  by_contra hlt
  rw [not_le] at hlt
  have hex : ∀ c', ∃ x, φ c' x < t := by
    intro c'
    obtain ⟨x, -, hx⟩ := hVmem c'
    refine ⟨x, ?_⟩
    rw [hx]
    exact lt_of_le_of_lt (hc (mem_univ c')) (hVc ▸ hlt)
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover (fun x => {c' | φ c' x < t})
    (fun x => isOpen_lt ((hφ.comp (Continuous.prodMk_left x)) ) continuous_const)
    (fun c' _ => by
      obtain ⟨x, hx⟩ := hex c'
      exact mem_iUnion.2 ⟨x, hx⟩)
  obtain ⟨c', hc'⟩ := hF F
  have := hFcov (mem_univ c')
  simp only [mem_iUnion] at this
  obtain ⟨k, hk, hlt'⟩ := this
  exact absurd (hc' k hk) (not_le.2 hlt')

end OMA.P255

open OMA.S_mo_223869 OMA.P255 in
theorem OMA.solution : type_of% @OMA.S_mo_223869.main := by
  constructor
  · intro n m _ _ A
    letI : TopologicalSpace (Fin n) := ⊥
    haveI : DiscreteTopology (Fin n) := ⟨rfl⟩
    haveI : Nonempty (Fin n) := ⟨0⟩
    obtain ⟨c, x₀, h⟩ := key (X := Fin n) (fun i => A i) continuous_of_discreteTopology
    refine ⟨c, x₀, fun t => ⟨?_, (h t).2⟩⟩
    rw [(h t).1]
    refine Iff.trans ?_ (signLP_iff (I := Fin n) (fun i => A i) t).symm
    constructor
    · intro hF
      obtain ⟨c', hc'⟩ := hF Finset.univ
      exact ⟨c', fun i => hc' i (Finset.mem_univ i)⟩
    · rintro ⟨c', hc'⟩ F
      exact ⟨c', fun k _ => hc' k⟩
  · intro d m _ X hX hne f hf
    haveI : CompactSpace X := isCompact_iff_compactSpace.mp hX
    haveI : Nonempty X := hne.to_subtype
    have hg : Continuous (fun x : X => fun j => f j x.val) :=
      continuous_pi fun j => (hf j).continuousOn.restrict
    obtain ⟨c, x₀, h⟩ := key (X := X) (fun x : X => fun j => f j x.val) hg
    refine ⟨c, x₀, fun t => ⟨?_, (h t).2⟩⟩
    rw [(h t).1]
    refine forall_congr' fun F => ?_
    rw [signLP_iff]
    constructor
    · rintro ⟨c', hc'⟩
      exact ⟨c', fun k => hc' k.val k.2⟩
    · rintro ⟨c', hc'⟩
      exact ⟨c', fun k hk => hc' ⟨k, hk⟩⟩
