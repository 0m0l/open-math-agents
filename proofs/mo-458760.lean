import OMAStatements.S_mo_458760
import Mathlib.Tactic.Ring

open OMA.S_mo_458760

namespace OMA.P_mo_458760

def left {L : ℝ} (h : 0 ≤ L) : Set.Icc (0 : ℝ) L := ⟨0, le_rfl, h⟩

def right {L : ℝ} (h : 0 ≤ L) : Set.Icc (0 : ℝ) L := ⟨L, h, le_rfl⟩

theorem ends {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    {f : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) M}
    (hf : Reparam L M f) : (f (left hL) : ℝ) = 0 ∧ (f (right hL) : ℝ) = M := by
  obtain ⟨a, ha⟩ := hf.2.2 (left hM)
  obtain ⟨b, hb⟩ := hf.2.2 (right hM)
  have hlo := hf.2.1 (show left hL ≤ a from a.property.1)
  have hhi := hf.2.1 (show b ≤ right hL from b.property.2)
  rw [ha] at hlo
  rw [hb] at hhi
  exact ⟨le_antisymm hlo (f (left hL)).property.1,
    le_antisymm (f (right hL)).property.2 hhi⟩

theorem lift {L M : ℝ} (hL : 0 ≤ L)
    (F : Set.Icc (0 : ℝ) L → ℝ) (hc : Continuous F) (hm : Monotone F)
    (hl : F (left hL) = 0) (hr : F (right hL) = M) :
    ∃ f : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) M,
      Reparam L M f ∧ ∀ t, (f t : ℝ) = F t := by
  have bounds (t : Set.Icc (0 : ℝ) L) : F t ∈ Set.Icc 0 M := by
    rw [← hl, ← hr]
    exact ⟨hm (show left hL ≤ t from t.property.1),
      hm (show t ≤ right hL from t.property.2)⟩
  refine ⟨fun t => ⟨F t, bounds t⟩, ⟨hc.subtype_mk bounds, fun _ _ hab => hm hab, ?_⟩,
    fun _ => rfl⟩
  intro y
  have hy : (y : ℝ) ∈ Set.Icc (F (left hL)) (F (right hL)) := by
    rw [hl, hr]
    exact y.property
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) L) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨t, ht⟩ := intermediate_value_univ (left hL) (right hL) hc hy
  exact ⟨t, Subtype.ext ht⟩

end OMA.P_mo_458760

open OMA.P_mo_458760

theorem OMA.solution : type_of% @OMA.S_mo_458760.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hL
    exact ⟨continuous_id, monotone_id, Function.surjective_id⟩
  · intro L M N hL hM hN f g hf hg
    exact ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1, hg.2.2.comp hf.2.2⟩
  · intro L M hL hM
    have hq : 0 ≤ M / L := div_nonneg hM.le hL.le
    obtain ⟨f, hf, _⟩ := lift hL.le (fun t => M / L * (t : ℝ))
      (continuous_const.mul continuous_subtype_val)
      (fun _ _ hab => mul_le_mul_of_nonneg_left hab hq)
      (mul_zero _) (div_mul_cancel₀ _ hL.ne')
    exact ⟨f, hf⟩
  · intro L M hL hM f g hf hg s hs hs'
    obtain ⟨hf0, hf1⟩ := ends hL.le hM.le hf
    obtain ⟨hg0, hg1⟩ := ends hL.le hM.le hg
    have hcf := continuous_subtype_val.comp hf.1
    have hcg := continuous_subtype_val.comp hg.1
    apply lift hL.le
    · exact (continuous_const.mul hcf).add (continuous_const.mul hcg)
    · intro a b hab
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hf.2.1 hab) (sub_nonneg.mpr hs'))
        (mul_le_mul_of_nonneg_left (hg.2.1 hab) hs)
    · rw [hf0, hg0]
      simp
    · rw [hf1, hg1]
      ring
