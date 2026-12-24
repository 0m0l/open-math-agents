import OMAStatements.S_mo_497162

-- Credit: @bigdegenenergy
namespace OMA.R_mo_497162_R1

open OMA.S_mo_497162 (Atlas ComplexAtlas HasKahlerForm Semistable
  ProjectiveCentralFiber IsFiber Coordinate RealTwoForm)

/-- The classical curve case, independent of any degeneration. A smooth partition
of unity patches positive local Hermitian area forms. They are of type (1,1),
and the patched form is closed because there are no three-forms on a real surface. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] (B : Atlas 1 M), ComplexAtlas B → HasKahlerForm B

/-- The remaining smoothing problem in complex dimension at least two. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (A : Atlas (n + 1) X) (B : Atlas n M) (π : X → ℂ),
    2 ≤ n → ComplexAtlas A → ComplexAtlas B → Semistable A π → ProjectiveCentralFiber A π →
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → IsFiber B A π t) → HasKahlerForm B

open scoped ContDiff

private theorem zeroDimensional {M : Type} [TopologicalSpace M] (B : Atlas 0 M) :
    HasKahlerForm B := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · intro a
    exact contDiffOn_const
  · intro a b x ha hb
    apply ContinuousAlternatingMap.ext
    intro v
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  · intro a u hu
    refine ⟨?_, ?_, ?_⟩
    · apply ContinuousAlternatingMap.ext
      intro v
      have hz := ContinuousAlternatingMap.map_eq_zero_of_eq (extDeriv (fun _ => (0 : RealTwoForm 0)) u)
        v (i := 0) (j := 1) (Subsingleton.elim _ _) (by decide)
      simpa using hz
    · intro v w
      rfl
    · intro v hv
      exact (hv (Subsingleton.elim v 0)).elim

/-- Properness supplies compactness for the curve case: take a positive real
parameter smaller than both the smoothing radius and the disk radius. -/
private theorem compactModel {n : ℕ} {X M : Type} [TopologicalSpace X]
    [TopologicalSpace M] {A : Atlas (n + 1) X} {B : Atlas n M} {π : X → ℂ}
    (hs : Semistable A π)
    (hf : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → IsFiber B A π t) :
    CompactSpace M := by
  obtain ⟨ε, hε, hf⟩ := hf
  let r : ℝ := min ε 1 / 2
  have hr : 0 < r := half_pos (lt_min hε zero_lt_one)
  have hrε : r < ε := lt_of_lt_of_le (half_lt_self (lt_min hε zero_lt_one)) (min_le_left _ _)
  have hr1 : r < 1 := lt_of_lt_of_le (half_lt_self (lt_min hε zero_lt_one)) (min_le_right _ _)
  let t : ℂ := (r : ℂ)
  have ht : ‖t‖ = r := by simp [t, abs_of_pos hr]
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at ht
    exact (ne_of_gt hr) ht.symm
  obtain ⟨e, he, hrange, _⟩ := hf t ht0 (ht.trans_lt hrε)
  have hk : ({t} : Set ℂ) ⊆ Metric.ball 0 1 := by
    rw [Set.singleton_subset_iff, Metric.mem_ball, dist_zero_right, ht]
    exact hr1
  have hc : IsCompact (Set.range e) := by
    rw [hrange]
    exact hs.2.2.1 {t} hk isCompact_singleton
  exact ⟨he.isCompact_iff.mpr (by simpa only [Set.image_univ] using hc)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_497162.main := by
  intro hcurve hhigher n X _ _ _ M _ _ _ A B π hA hB hs hp hf
  cases n with
  | zero => exact zeroDimensional B
  | succ n =>
    cases n with
    | zero =>
      letI : CompactSpace M := compactModel hs hf
      exact hcurve M B hB
    | succ n => exact hhigher _ X M A B π (by omega) hA hB hs hp hf

end OMA.R_mo_497162_R1
