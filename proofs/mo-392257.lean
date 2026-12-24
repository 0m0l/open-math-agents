import OMAStatements.S_mo_392257

-- Problem: union of the entire curves in a non-compact domain (MathOverflow 392257)
-- Upstream: formal-conjectures statements/mo-392257.lean (declaration OMA.S_mo_392257.main)
-- Credit: @yhay81
-- Liouville: the second coordinate is bounded, hence constant c; the first is non-constant,
-- so it takes a value of norm ≤ 1 (else its inverse is bounded and constant), forcing ‖c‖ < 1.

namespace OMA.P392257

open OMA.S_mo_392257

theorem X_open : IsOpen X := by
  have : X = {p : ℂ × ℂ | ‖p.2‖ < 3} ∩ ({p | 1 < ‖p.1‖} ∪ {p | ‖p.2‖ < 1}) := by
    ext p
    simp only [X, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union]
    constructor
    · grind
    · grind
  rw [this]
  refine IsOpen.inter ?_ (IsOpen.union ?_ ?_)
  · exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  · exact isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  · exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

theorem union_eq : (⋃ f ∈ S, Set.range f) = {p : ℂ × ℂ | ‖p.2‖ < 1} := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, ⟨hf, hX, a, b, hab⟩, w, rfl⟩
    have hd2 : Differentiable ℂ fun z => (f z).2 := fun z => (hf z).snd
    have hd1 : Differentiable ℂ fun z => (f z).1 := fun z => (hf z).fst
    have hc : ∀ z, (f z).2 = (f 0).2 := by
      intro z
      refine hd2.apply_eq_apply_of_bounded ?_ z 0
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 3)).subset ?_
      rintro _ ⟨x, rfl⟩
      rw [mem_ball_zero_iff]
      exact (hX x).1
    have h1ne : (f a).1 ≠ (f b).1 := by grind
    obtain ⟨z, hz⟩ : ∃ z, ‖(f z).1‖ ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have hne : ∀ z, (f z).1 ≠ 0 := fun z h => by
        have := hcon z; rw [h, norm_zero] at this; linarith
      have hg : Differentiable ℂ fun z => ((f z).1)⁻¹ := hd1.inv hne
      have := hg.apply_eq_apply_of_bounded ?_ a b
      · exact h1ne (inv_injective this)
      · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
        rintro _ ⟨x, rfl⟩
        rw [mem_closedBall_zero_iff, norm_inv]
        exact inv_le_one_of_one_le₀ (hcon x).le
    have := (hX z).2 hz
    rw [hc z] at this
    rw [hc w]
    exact this
  · intro hp
    refine ⟨fun z => (z + p.1, p.2), ⟨?_, ?_, 0, 1, ?_⟩, 0, by simp⟩
    · simp
    · intro z
      exact ⟨by linarith, fun _ => hp⟩
    · grind

end OMA.P392257

open OMA.S_mo_392257 OMA.P392257 in
theorem OMA.solution : type_of% @OMA.S_mo_392257.main := by
  have hY : IsOpen {p : ℂ × ℂ | ‖p.2‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  refine ⟨X_open, union_eq, ?_, ?_, ?_⟩
  · rw [union_eq, hY.interior_eq]
    exact ⟨0, by simp⟩
  · refine ⟨?_, fun h => ?_⟩
    · norm_num
    · simp_all
  · rw [union_eq]
    show ¬ ‖(2 : ℂ)‖ < 1
    simp
