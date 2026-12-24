import OMAStatements.S_mo_487443
import Mathlib

open OMA.S_mo_487443

namespace OMA_Helpers

lemma increasing {f : ℝ → ℝ} (hc : Continuous f) (hm : StrictMono f)
    (hs : Function.Surjective f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.Bijective (line f 1 t) := by
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  constructor
  · suffices StrictMono (line f 1 t) from this.injective
    intro x y hxy
    simp only [line, one_mul]
    rcases lt_or_eq_of_le ht₀ with h | h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hm hxy).le ht₁)
        (mul_lt_mul_of_pos_left hxy h)
    · rw [← h]
      simpa using hm hxy
  · intro y
    obtain ⟨x, hx⟩ := hs y
    have hcont : Continuous (line f 1 t) := by unfold line; fun_prop
    apply intermediate_value_univ (min x y) (max x y) hcont
    constructor
    · simp only [line, one_mul]
      have h := (hm.monotone (min_le_left x y)).trans hx.le
      linarith [mul_le_mul_of_nonneg_left h ht₁,
        mul_le_mul_of_nonneg_left (min_le_right x y) ht₀]
    · simp only [line, one_mul]
      have h := hx.ge.trans (hm.monotone (le_max_left x y))
      linarith [mul_le_mul_of_nonneg_left h ht₁,
        mul_le_mul_of_nonneg_left (le_max_right x y) ht₀]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_487443.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    have hor : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (s = 1 ↔ f 0 < f 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (line f s t) := by
      rcases f.continuous.strictMono_of_inj f.injective with hm | hm
      · exact ⟨1, Or.inl rfl, iff_of_true rfl (hm zero_lt_one),
          fun _ ht => OMA_Helpers.increasing f.continuous hm f.surjective ht⟩
      · refine ⟨-1, Or.inr rfl, iff_of_false (by norm_num) (hm zero_lt_one).not_gt, ?_⟩
        intro t ht
        have hn : Function.Bijective (fun x : ℝ => -x) := neg_involutive.bijective
        have hb := OMA_Helpers.increasing (f := fun x => -f x) f.continuous.neg
          (fun _ _ h => neg_lt_neg (hm h)) (hn.surjective.comp f.surjective) ht
        have he : line f (-1) t = (fun x : ℝ => -x) ∘ line (fun x => -f x) 1 t := by
          funext x
          simp only [Function.comp_apply, line]
          ring
        rw [he]
        exact hn.comp hb
    obtain ⟨s, hs, ho, hb⟩ := hor
    refine ⟨s, hs, ho, hb, fun x => by simp [line], ?_⟩
    intro t x
    unfold line
    ring
  · intro P _ F s hF
    have h : Continuous (fun q : P × ℝ × ℝ => F q.1 q.2.2) :=
      hF.comp (continuous_fst.prodMk continuous_snd.snd)
    unfold line
    fun_prop
  · rintro ⟨H, hc, hi, h₀, h₁⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      ((hc 0).sub (hc 1)).continuousOn (show (0 : ℝ) ∈ _ from
        ⟨by norm_num [h₀], by norm_num [h₁]⟩)
    exact zero_ne_one (hi t ht (sub_eq_zero.mp he))
