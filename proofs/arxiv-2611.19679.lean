import OMAStatements.S_arxiv_2611_19679
import Mathlib

namespace OMA.P_arxiv_2611_19679
open OMA.S_arxiv_2611_19679

theorem ttc_eq (Z : Prediction) (T s : ℝ) (x : State) (c : ℝ) (hc : firstContact Z T s x c) :
    ttc Z T s x = c - s := by
  obtain ⟨⟨⟨hcI, hcz⟩, hcmin⟩, hcT, hcv⟩ := hc
  unfold ttc
  congr 1
  apply IsLeast.csInf_eq
  refine ⟨Set.mem_insert_of_mem _ ⟨hcI, hcz, hcv⟩, ?_⟩
  rintro r (rfl | ⟨hrI, hrz, -⟩)
  · exact hcT.le
  · exact hcmin ⟨hrI, hrz⟩

end OMA.P_arxiv_2611_19679

open OMA.S_arxiv_2611_19679 OMA.P_arxiv_2611_19679 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hinit hcoc hcont s x hdom k hk0 hk
  obtain ⟨hs0, hsT, hx1, c, hc⟩ := hdom
  have hc' := hc
  obtain ⟨⟨⟨hcI, hcz⟩, hcmin⟩, hcT, hcv⟩ := hc'
  rw [ttc_eq Z T s x c hc] at hk ⊢
  have hsI : s ∈ Set.Icc 0 (T + 1) := ⟨hs0, by linarith⟩
  have hs'I : s + k ∈ Set.Icc 0 (T + 1) := ⟨by linarith, by linarith [hcI.2]⟩
  have hcoc' : ∀ u ∈ Set.Icc (0:ℝ) (T + 1), Z (s + k) (Z s x (s + k)) u = Z s x u :=
    fun u hu => hcoc s hsI x (s + k) hs'I u hu
  have hcI' : c ∈ Set.Icc (0:ℝ) (T + 1) := ⟨by linarith [hcI.1], by linarith [hcI.2]⟩
  have hfc : firstContact Z T (s + k) (Z s x (s + k)) c := by
    refine ⟨⟨⟨⟨by linarith, hcI.2⟩, by rw [hcoc' c hcI']; exact hcz⟩, ?_⟩, hcT,
      by rw [hcoc' c hcI']; exact hcv⟩
    rintro r ⟨hrI, hrz⟩
    have hrI' : r ∈ Set.Icc (0:ℝ) (T + 1) := ⟨by linarith [hrI.1], by linarith [hrI.2]⟩
    rw [hcoc' r hrI'] at hrz
    exact hcmin ⟨⟨by linarith [hrI.1], hrI.2⟩, hrz⟩
  have hpos : 0 < (Z s x (s + k)).1 := by
    by_contra hneg
    push Not at hneg
    have hcon : ContinuousOn (fun r => (Z s x r).1) (Set.Icc s (s + k)) :=
      (hcont s hsI x).mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, hcI.2]⟩)
    have hx0 : (Z s x s).1 = x.1 := by rw [hinit s hsI x]
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by linarith) hcon
      ⟨hneg, by rw [hx0]; exact hx1.le⟩
    have := hcmin ⟨⟨hr.1, by linarith [hr.2]⟩, hr0⟩
    linarith [hr.2]
  refine ⟨⟨by linarith, by linarith, hpos, c, hfc⟩, ?_⟩
  rw [ttc_eq Z T (s + k) _ c hfc]
  ring
