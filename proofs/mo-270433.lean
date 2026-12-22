import OMAStatements.S_mo_270433
import Mathlib
namespace OMA.S_mo_270433

theorem values_eq (x : ℝ) : values x = max 0 (min (4 * x - 1) |4 * x - 3|) := by
  unfold values
  split_ifs with h1 h2 h3
  · symm; apply max_eq_left; exact (min_le_left _ _).trans (by linarith)
  · rw [abs_of_neg (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_pos (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]

theorem values_cont : Continuous values := by
  have : values = fun x => max 0 (min (4 * x - 1) |4 * x - 3|) := funext values_eq
  rw [this]; fun_prop

theorem values_mem (x : I) : values x ∈ I := by
  obtain ⟨h0, h1⟩ := x.2
  rw [values_eq]
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  rcases le_total (x : ℝ) (1 / 2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · refine (min_le_right _ _).trans ?_
    rw [abs_le]; constructor <;> linarith

noncomputable def q : C(I, I) := ⟨fun x => ⟨values x, values_mem x⟩,
  Continuous.subtype_mk (values_cont.comp continuous_subtype_val) _⟩

theorem values_le (x : ℝ) (h : x ≤ 1 / 4) : values x = 0 := by
  unfold values; rw [if_pos h]

end OMA.S_mo_270433

open OMA.S_mo_270433 in
theorem OMA.solution : type_of% @OMA.S_mo_270433.main := by
  refine ⟨fun Z _ g H hH => ⟨H, fun z => by rw [hH]; rfl, fun z t => rfl⟩, q, fun x => rfl, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      apply Subtype.ext
      show values x = 0
      rw [show (x : ℝ) = 0 from congrArg Subtype.val hx]
      norm_num [values]
    · intro hx
      apply Subtype.ext
      show values x = 1
      rw [show (x : ℝ) = 1 from congrArg Subtype.val hx]
      norm_num [values]
  · intro hl
    obtain ⟨L, hL0, hL⟩ := hl (ContinuousMap.const Unit 0) ⟨fun p => p.2, continuous_snd⟩ (by
      intro z
      apply Subtype.ext
      show (0 : ℝ) = values 0
      norm_num [values])
    let φ : I → ℝ := fun t => (L ((), t) : ℝ)
    have hφ : Continuous φ := continuous_subtype_val.comp (L.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    have h0 : φ 0 = 0 := by
      show ((L ((), 0)) : ℝ) = 0
      rw [hL0]; rfl
    have hq : ∀ t, values (φ t) = t := fun t => congrArg Subtype.val (hL () t)
    have h1 : 1 / 4 < φ 1 := by
      by_contra hc
      push Not at hc
      have := hq 1
      rw [values_le _ hc] at this
      norm_num at this
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hφ (show (1 / 8 : ℝ) ∈ Set.Icc (φ 0) (φ 1) by
      rw [h0]; constructor <;> linarith)
    have := hq t
    rw [ht, values_le _ (by norm_num)] at this
    have ht0 : t = 0 := Subtype.ext this.symm
    rw [ht0, h0] at ht
    norm_num at ht
  · intro hpc
    have hm : ∀ x : I, (x : ℝ) = 1 / 2 ∨ (x : ℝ) = 1 → q x = 1 := by
      intro x hx
      apply Subtype.ext
      show values x = 1
      rcases hx with h | h <;> rw [h] <;> norm_num [values]
    let a : {x : I // q x = 1} := ⟨⟨1 / 2, by constructor <;> norm_num⟩, hm _ (Or.inl rfl)⟩
    let b : {x : I // q x = 1} := ⟨1, hm _ (Or.inr rfl)⟩
    obtain ⟨γ⟩ := hpc.joined a b
    let ψ : unitInterval → ℝ := fun s => ((γ s).1 : ℝ)
    have hψ : Continuous ψ := continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hψ (show (3 / 4 : ℝ) ∈ Set.Icc (ψ 0) (ψ 1) by
      simp only [ψ, γ.source, γ.target, a, b]
      constructor <;> norm_num)
    have h1 := congrArg Subtype.val (γ s).2
    change values ((γ s).1 : ℝ) = 1 at h1
    change ((γ s).1 : ℝ) = 3 / 4 at hs
    rw [hs] at h1
    norm_num [values] at h1
