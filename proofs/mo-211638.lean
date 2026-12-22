import OMAStatements.S_mo_211638
import Mathlib

open Set Filter Topology

namespace OMA.P_mo_211638
open OMA.S_mo_211638

lemma plid : PLTranslation (fun t => t) := by
  intro R _
  refine ⟨{((1 : ℝ), (1 : ℝ), (0 : ℝ))}, ?_⟩
  intro t _ x _
  exact ⟨_, Finset.mem_singleton_self _, by ring⟩

lemma cid : ContinuousOn (fun t : ℝ => t) (Icc 0 1) := continuousOn_id

lemma csq : ContinuousOn (fun t : ℝ => t ^ 2) (Icc 0 1) := (continuous_pow 2).continuousOn

lemma tend (x : ℝ) : Tendsto (fun t : ℝ => t ^ 2) (𝓝[Icc 0 1] x) (𝓝[Icc 0 1] (x ^ 2)) :=
  ((continuous_pow 2).continuousWithinAt).tendsto_nhdsWithin
    (fun y hy => ⟨sq_nonneg y, by nlinarith [hy.1, hy.2]⟩)

lemma notPL : ¬ PLTranslation (fun t : ℝ => t ^ 2) := by
  intro hPL
  obtain ⟨s, hs⟩ := hPL 1 one_pos
  have hc : ∀ t : Icc (0 : ℝ) 1, ∃ c : s, t.1 ^ 2 = c.1.1 * t.1 + c.1.2.2 := by
    intro t
    obtain ⟨c, hcs, hc⟩ := hs t.1 t.2 0 ⟨by norm_num, by norm_num⟩
    exact ⟨⟨c, hcs⟩, by linarith⟩
  choose F hF using hc
  have : Infinite (Icc (0 : ℝ) 1) := (Set.Icc_infinite zero_lt_one).to_subtype
  obtain ⟨c, hcinf⟩ := Finite.exists_infinite_fiber F
  obtain ⟨⟨a, ha⟩⟩ := (inferInstance : Nonempty (F ⁻¹' {c}))
  obtain ⟨⟨b, hb⟩, hba⟩ := exists_ne (⟨a, ha⟩ : F ⁻¹' {c})
  obtain ⟨⟨d, hd⟩, hdab⟩ := Infinite.exists_notMem_finset ({⟨a, ha⟩, ⟨b, hb⟩} : Finset (F ⁻¹' {c}))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdab
  have ea := hF a
  have eb := hF b
  have ed := hF d
  rw [show F a = c from ha] at ea
  rw [show F b = c from hb] at eb
  rw [show F d = c from hd] at ed
  have hab : a.1 ≠ b.1 := fun h => hba (Subtype.ext (Subtype.ext h.symm))
  have had : a.1 ≠ d.1 := fun h => hdab.1 (Subtype.ext (Subtype.ext h.symm))
  have hbd : b.1 ≠ d.1 := fun h => hdab.2 (Subtype.ext (Subtype.ext h.symm))
  have k1 : (a.1 - b.1) * (a.1 + b.1 - c.1.1) = 0 := by linear_combination ea - eb
  have k2 : (a.1 - d.1) * (a.1 + d.1 - c.1.1) = 0 := by linear_combination ea - ed
  rcases mul_eq_zero.mp k1 with h | h
  · exact hab (sub_eq_zero.mp h)
  rcases mul_eq_zero.mp k2 with h' | h'
  · exact had (sub_eq_zero.mp h')
  exact hbd (by linarith)

end OMA.P_mo_211638

open OMA.S_mo_211638 OMA.P_mo_211638 in
theorem OMA.solution : type_of% @OMA.S_mo_211638.main := by
  rintro ⟨T, hT⟩
  have hid := (hT _ cid).mpr plid
  apply notPL
  refine (hT _ csq).mp ?_
  intro x hx
  have hx2 : x ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
  exact Filter.Tendsto.comp (hid (x ^ 2) hx2) (tend x)
